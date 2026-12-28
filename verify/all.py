#!/usr/bin/env python3
"""Every check of this repository with one command. It stops at the first failure.

    python3 verify/all.py            all 26 values; about two hours, 120 GB of disk space, 32 GB of memory
    python3 verify/all.py --small    the values for m <= 15; a few minutes, 3 GB

Needed: Python 3.11 or later, Lean (elan installs the right version), Java 17 or later. The first run downloads Mathlib.
Interrupted runs can be restarted; finished proof files are kept."""
import argparse, os, shutil, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")
ap = argparse.ArgumentParser()
ap.add_argument("--small", action="store_true", help="only the values for m <= 15")
ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2), help="programs that run at the same time")
ap.add_argument("--memory", type=int, default=12, help="memory for the Java program, in GB")
a = ap.parse_args()
if sys.version_info < (3, 11):
    sys.exit("Python 3.11 or later is needed")
for tool, why in ("lake", "install Lean with elan"), ("java", "install Java 17 or later"):
    if not shutil.which(tool):
        sys.exit(f"{tool} not found: {why}")
main, audit = ("Small", "AuditSmall") if a.small else ("Row", "Audit")
lake = {**os.environ, "LEAN_NUM_THREADS": str(a.jobs if a.small else min(a.jobs, 4))}     # the largest files need up to 7 GB each
java = ["java", f"-Xmx{a.memory}g", "verify/VerifyAll.java", "--jobs", str(a.jobs), "--upto", "15" if a.small else "25"]
START = time.time()


def run(what, cmd, cwd=ROOT, env=None):
    print(f"\n== {what}", flush=True)
    t = time.time()
    if subprocess.run(cmd, cwd=cwd, env=env).returncode:
        sys.exit(f"FAILED: {what}")
    print(f"== done, {time.time() - t:.0f} s", flush=True)


run("Lower bounds, from the definition", [sys.executable, "verify/verify_colourings.py"])
run("Small cases, by exhaustive search", [sys.executable, "verify/verify_small.py"])
if not os.path.exists(os.path.join(LEAN, ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean")):
    run("Lean: Mathlib", ["lake", "exe", "cache", "get"], LEAN)
run("Lean: general theorems", ["lake", "build"], LEAN, lake)
run("Lean: their axioms", ["lake", "env", "lean", "AuditCore.lean"], LEAN)
run("Making the proof files", [sys.executable, "certificates/make.py", "--jobs", str(a.jobs)] + ["--small"] * a.small)
run("Proof files, without Lean", java)
run("Damaged proof files, without Lean", java + ["--damage", "60"])
run("Lean: main theorem", ["lake", "build", f"GreenTao.{main}"], LEAN, lake)
run("Lean: its axioms", ["lake", "lean", f"{audit}.lean"], LEAN)
print(f"\nAll checks passed, {(time.time() - START) / 60:.0f} minutes.")
