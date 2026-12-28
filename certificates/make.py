#!/usr/bin/env python3
"""Build the impossibility proofs behind the upper bounds. Python standard library and the Lean toolchain only.

    python3 certificates/make.py --small [--jobs 6]    the values for m <= 15, a few minutes
    python3 certificates/make.py --kernel [--jobs 6]   the values for m <= 12, checked by the Lean kernel alone
    python3 certificates/make.py [--jobs 6]            all values, about 1.5 hours, 120 GB of disk space

1. Lean writes one CNF for every step of the table in lean/GreenTao/RowDefs.lean (cnf/).
2. CaDiCaL, which ships with Lean, refutes each CNF. The proof is trimmed and renumbered (lrat/).
3. Files lean/GreenTao/RowC*.lean are written. In them Lean checks every proof. Row.lean combines them.
   With --small the files are SmallC*.lean and Small.lean, and only the steps listed in SmallDefs.lean are used.
   With --kernel they are KernelP*.lean and KernelRow.lean, and the steps are listed in KernelDefs.lean.

Nothing in this script has to be trusted: Lean rebuilds each CNF itself and rejects a proof that does not fit.
Interrupted runs can be restarted."""
import argparse, hashlib, json, os, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(os.path.dirname(HERE), "lean")
CNF, LRAT = os.path.join(HERE, "cnf"), os.path.join(HERE, "lrat")
GROUP_BYTES, GROUP_FILES = 250e6, 60
# version: (file with the definitions, prefix of the generated files, main file, table, steps, values, general theorem, m)
VERSIONS = {"full": ("RowDefs", "RowC", "Row", "T", "s", "values", "main", 25),
            "small": ("SmallDefs", "SmallC", "Small", "TS", "t", "smallValues", "main_small", 15),
            "kernel": ("KernelCert", "KernelP", "KernelRow", "TK", "k", "kernelValues", "main_kernel", 12)}


def names(meta, steps):
    """Certificate names: s<i>, or s<i>_<c> for a step that is split into cases."""
    return [f"s{i}" + (f"_{c}" if str(i) in meta["cases"] else "")
            for i in steps for c in range(3 ** len(meta["cases"].get(str(i), [])))]


def cnf_term(meta, name, table="T", pos=None):
    """The formula of a certificate; pos is the position of its step in the table."""
    i, _, c = name[1:].partition("_")
    pos = i if pos is None else pos
    return f"caseCnf C {table} {pos} {meta['cases'][i]} {c}" if c else f"stepCnf C {table} {pos}"


def export(meta, todo, jobs):
    """Let Lean write the CNF files, in several processes."""
    def run(k):
        src = os.path.join(CNF, f"export{k}.lean")
        with open(src, "w", encoding="utf-8", newline="\n") as f:
            f.write("import GreenTao.RowDefs\nopen Grt.Win Grt.Row\n"
                    "def out (f : String) (c : Std.Sat.CNF Nat) : IO Unit := do\n"
                    f"  IO.FS.writeFile s!\"{CNF.replace(os.sep, '/')}/{{f}}.tmp\" c.dimacs\n"
                    f"  IO.FS.rename s!\"{CNF.replace(os.sep, '/')}/{{f}}.tmp\" s!\"{CNF.replace(os.sep, '/')}/{{f}}.cnf\"\n")
            f.writelines(f'#eval out "{n}" ({cnf_term(meta, n)})\n' for n in todo[k::jobs])
        subprocess.run(["lake", "env", "lean", src], cwd=LEAN, check=True)
        os.remove(src)
    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(run, range(min(jobs, len(todo)))))


def solve(args):
    """Refute one CNF; keep only the proof lines that the empty clause depends on."""
    cadical, name = args
    cnf, out = os.path.join(CNF, name + ".cnf"), os.path.join(LRAT, name + ".lrat")
    raw = out + ".raw"
    t0 = time.time()
    with open(cnf) as f:
        m = int(f.readline().split()[3])
    code = subprocess.run([cadical, "-q", "--unsat", "--lrat", "--no-binary", cnf, raw], stdout=subprocess.DEVNULL).returncode
    if code != 20:
        raise RuntimeError(f"{name}: CaDiCaL returned {code}, expected 20 (unsatisfiable)")
    lines, order, last = {}, [], None
    with open(raw) as f:
        for line in f:
            w = line.split()
            if w[1] == "d":
                continue
            z, i = w.index("0"), int(w[0])
            hints = list(map(int, w[z + 1:-1]))
            assert all(h > 0 for h in hints), "RAT step"
            lines[i] = (w[1:z], hints)
            order.append(i)
            if z == 1:
                last = i
                break
    if last is None:
        raise RuntimeError(f"{name}: the proof is incomplete; is the disk full?")
    need = {last}
    for i in reversed(order):
        if i in need:
            need.update(h for h in lines[i][1] if h > m)
    new, k = {}, m
    with open(out + ".tmp", "w", newline="\n") as f:
        for i in order:
            if i in need:
                k += 1
                new[i] = k
                clause, hints = lines[i]
                f.write(f"{k} {' '.join(clause + ['0'])} {' '.join(str(h if h <= m else new[h]) for h in hints)} 0\n")
    os.remove(raw)
    os.replace(out + ".tmp", out)
    return name, time.time() - t0


def sha(name):
    with open(os.path.join(LRAT, name + ".lrat"), "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def write_groups(meta, todo, steps, version):
    defs, prefix, _, table, thm, *_ = VERSIONS[version]
    limit = 3e6 if version == "kernel" else GROUP_BYTES
    place = {str(i): k for k, i in enumerate(steps)}
    size = lambda n: os.path.getsize(os.path.join(LRAT, n + ".lrat"))
    groups, total = [], 0
    for n in todo:
        if not groups or total + size(n) > limit or len(groups[-1]) == GROUP_FILES:
            groups.append([])
            total = 0
        groups[-1].append(n)
        total += size(n)
    for f in os.listdir(os.path.join(LEAN, "GreenTao")):
        if f.startswith(prefix) and f.endswith(".lean"):
            os.remove(os.path.join(LEAN, "GreenTao", f))
    for k, g in enumerate(groups):
        s = (f"module\n\npublic import GreenTao.{defs}\nmeta import GreenTao.{defs}\n\n"
             "/-! Generated by certificates/make.py. -/\n\n-- the time limit is too short for the largest certificates\nset_option maxHeartbeats 0\n\n"
             + ("set_option maxRecDepth 100000\n\n" if version == "kernel" else "") + "namespace Grt.Row\n\nopen Grt.Win\n\n")
        for n in g:
            if version == "kernel":
                pos = place[n[1:]]
                s += f"public theorem {thm}{pos} : Step C {table} {pos} := by\n  kernel_cert \"../../certificates/lrat/{n}.lrat\"\n\n"
                continue
            i, _, c = n[1:].partition("_")
            pos, cnf = place[i], cnf_term(meta, n, table, place[i])
            goal, check, use = ((f"({cnf}).Unsat", f"Std.Tactic.BVDecide.Reflect.verifyCert ({cnf}) cert", "unsat_of_cert")
                                if c else (f"Step C {table} {pos}", f"stepOK C {table} {pos} cert", "step_of_ok"))
            s += (f"public theorem {thm}{pos}{'_' + c if c else ''} : {goal} := by\n  have h : ∃ cert, {check} = true :=\n"
                  f"    ⟨include_str \"../../certificates/lrat/{n}.lrat\", by native_decide⟩\n  exact h.elim fun _ h => {use} h\n\n")
        with open(os.path.join(LEAN, "GreenTao", f"{prefix}{k}.lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(s + "end Grt.Row\n")
    return len(groups)


def write_row(meta, groups, steps, version):
    _, prefix, file, table, t, defs, main, M = VERSIONS[version]
    n, vals = len(steps), meta["values"][:M + 1]
    title, name = {"full": ("", "grt_values"), "small": (" for small `m`", "grt_values_small"),
                   "kernel": (", checked by the kernel", "grt_values_kernel")}[version]
    all_steps = "steps" if version == "full" else f"steps_{version}"
    s = "module\n\n" + "".join(f"public import GreenTao.{prefix}{k}\n" for k in range(groups))
    s += f"\n/-! Generated by certificates/make.py: the main theorem{title}. -/\n\nnamespace Grt.Row\n\nopen Grt.Win\n\n"
    for k, i in enumerate(steps):
        br = meta["cases"].get(str(i))
        if br:
            s += (f"theorem {t}{k} : Step C {table} {k} := by\n  refine step_of_cases (br := {br}) (by decide +kernel) fun c hc => ?_\n"
                  f"  have hl : (words ({br} : List ℕ).length).length = {3 ** len(br)} := by decide +kernel\n"
                  "  rw [hl] at hc\n  interval_cases c\n" + "".join(f"  · exact {t}{k}_{c}\n" for c in range(3 ** len(br))) + "\n")
    s += (f"set_option maxRecDepth 20000 in\ntheorem {all_steps} : ∀ i < {n}, Step C {table} i := by\n  intro i hi\n  interval_cases i\n"
          + "".join(f"  · exact {t}{k}\n" for k in range(n)))
    s += f'''
/-- The values of `grt(2^m;3,3)` for `m = 0, …, {M}`. -/
@[expose] public def {defs} : List ℕ := {vals}

/-- **Main theorem{title}.** For every `m ≤ {M}`, `{defs}[m]` is the least `n` such that every colouring of the first `n`
primes with `m` colours of forbidden length 2 and two colours of forbidden length 3 contains a forbidden progression. -/
public theorem {name} :
    ∀ m ≤ {M}, IsLeast {{n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col}} ({defs}.getD m 0) := by
  intro m hm
  have h := {main} {all_steps} (m := m) (by omega)
  have e : ∀ m < {M + 1}, (J.getD m (0, 0)).1 = {defs}.getD m 0 := by decide
  rwa [e m (by omega)] at h

end Grt.Row
'''
    with open(os.path.join(LEAN, "GreenTao", file + ".lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(s)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--small", dest="version", action="store_const", const="small", default="full", help="only the values for m <= 15")
    ap.add_argument("--kernel", dest="version", action="store_const", const="kernel", help="only m <= 12, without native_decide")
    a = ap.parse_args()
    with open(os.path.join(HERE, "cases.json")) as f:
        meta = json.load(f)
    steps = list(range(meta["steps"])) if a.version == "full" else meta[a.version]
    todo = names(meta, steps)
    os.makedirs(CNF, exist_ok=True)
    os.makedirs(LRAT, exist_ok=True)
    subprocess.run(["lake", "build", "GreenTao.RowDefs"], cwd=LEAN, check=True)
    prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=LEAN, check=True, capture_output=True, text=True).stdout.strip()
    cadical = os.path.join(prefix, "bin", "cadical" + (".exe" if os.name == "nt" else ""))
    missing = [n for n in todo if not os.path.exists(os.path.join(LRAT, n + ".lrat"))]
    export(meta, [n for n in missing if not os.path.exists(os.path.join(CNF, n + ".cnf"))], a.jobs)
    print(f"{len(todo)} proofs, {len(missing)} to make", flush=True)
    with ProcessPoolExecutor(a.jobs) as ex:
        for k, (n, t) in enumerate(ex.map(solve, [(cadical, n) for n in reversed(missing)]), 1):
            if t > 60 or k % 50 == 0:
                print(f"{k}/{len(missing)}  {n}  {t:.0f} s", flush=True)
    with ThreadPoolExecutor(a.jobs) as ex:
        got = dict(zip(todo, ex.map(sha, todo)))
    ref = os.path.join(HERE, "sha256.txt")
    if os.path.exists(ref):
        with open(ref) as f:
            want = {l.split()[1][:-5]: l.split()[0] for l in f}
        diff = [n for n in todo if want.get(n) != got[n]]
        print(f"sha256: {len(todo) - len(diff)} of {len(todo)} proofs are identical to the ones I checked"
              + (f"; different (not an error, Lean decides): {diff[:5]}" if diff else ""))
    elif a.version == "full":
        with open(ref, "w", newline="\n") as f:
            f.writelines(f"{got[n]}  {n}.lrat\n" for n in sorted(todo))
    write_row(meta, write_groups(meta, todo, steps, a.version), steps, a.version)
    print("next: cd lean && lake build GreenTao.{} && lake env lean Audit{}.lean".format(
        VERSIONS[a.version][2], {"full": "", "small": "Small", "kernel": "Kernel"}[a.version]))


if __name__ == "__main__":
    main()
