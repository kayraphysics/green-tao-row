# What Lean verifies

**The whole theorem is stated and proved in Lean**, from the definition to all 26 values. For m ≤ 12 there is a proof that rests on the Lean kernel alone. The upper bounds for larger m use `native_decide`, so they rest on more. This page says on what.

## The statement

```lean
def Good {m : ℕ} (n : ℕ) (k : Fin m → ℕ) (col : ℕ → Fin m) : Prop :=
  ∀ c : Fin m, ∀ a d : ℕ, 0 < d → ¬ ∀ j < k c, ∃ i < n, nth Nat.Prime i = a + j * d ∧ col i = c

def kk (m : ℕ) (c : Fin (m + 2)) : ℕ := if c.val < m then 2 else 3

theorem grt_values : ∀ m ≤ 25,
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} (values.getD m 0)
```

`col i` is the colour of the prime number `i` (counted from 0), `kk m` gives the forbidden lengths 2, …, 2, 3, 3, and `Good` says that no colour `c` contains a progression with `kk m c` terms. To trust the result you need to read these definitions and `values`; `Nat.Prime`, `Nat.nth` and `IsLeast` are Mathlib's.

**Why this is the usual definition.** Kullmann defines $`\mathrm{grt}(k_1,\dots,k_r)`$ as the least $`n`$ such that, however the first $`n`$ primes are split into $`r`$ sets, some set number $`c`$ contains an arithmetic progression of length $`k_c`$. In Lean:

- the split is `col`, with `r = m + 2`. It colours all natural numbers, but `Good` looks only at `i < n`, the first `n` primes;
- a progression of length `k c` is `a, a + d, a + 2 * d, …` with `0 < d`. The formula says that each term is the prime number `i` for some `i < n` and that this `i` has the colour `c`;
- `Good n k col` says that no colour has such a progression, so `¬ Good` says that some colour has one;
- `kk m` is 2 for the first `m` colours and 3 for the last two. This is what $`2^m;3,3`$ means. Two different primes always form a progression of length 2, so each of the first `m` colours is used at most once: this is the "leaving out" in the README;
- `IsLeast S N` says that `N` lies in `S` and that nothing smaller does.

The tests below do not test the definition, so please read it.

## Verified with the standard axioms only

| Lean theorem | [Proof](PROOF.md) |
| :-- | :-- |
| [`not_good_of_need`](lean/GreenTao/Bridge.lean), `good_of_valid`, `isLeast_of` | Section 2: from colourings to leaving out primes, and back |
| [`need_of_unsat`](lean/GreenTao/Window.lean) | Section 4: if the formula has no solution, the window needs at least `t + 1` removals |
| [`need_of_unsat_cubes`](lean/GreenTao/Cubes.lean), `step_of_cases` | Section 4: the same with a split into cases |
| [`claims_of_steps`](lean/GreenTao/Chain.lean) | Section 4: all steps together prove the table |
| [`PL_check`](lean/GreenTao/RowDefs.lean), `nth_eq` | the listed numbers are the first 119 primes |
| [`lower`](lean/GreenTao/RowDefs.lean) | all 26 lower bounds |
| [`main`](lean/GreenTao/RowDefs.lean) | all 26 values, if every step of the table holds |
| [`step_of_follow`](lean/GreenTao/Kernel.lean) | the checker of the kernel version is correct |
| [`main_kernel`](lean/GreenTao/KernelDefs.lean) | the values for m ≤ 12, if the 105 selected steps hold |
| [`main_small`](lean/GreenTao/SmallDefs.lean) | the values for m ≤ 15, if the 140 selected steps hold |

[`AuditCore.lean`](lean/AuditCore.lean) checks that these use only `propext`, `Classical.choice` and `Quot.sound`.

## The kernel version: m ≤ 12

[`grt_values_kernel`](lean/GreenTao/KernelRow.lean) states the values for m ≤ 12. It uses only the three standard axioms; [`AuditKernel.lean`](lean/AuditKernel.lean) checks this.

The certificates are the same as in the full version, but they are checked by a second checker, [`Kernel.lean`](lean/GreenTao/Kernel.lean), which the kernel itself evaluates. A clause is stored as one natural number with one bit for each literal, because the kernel computes quickly with large numbers. The correctness of this checker is proved in the same file (`rup_sound`, `go_sound`, `step_of_follow`). The tactic in [`KernelCert.lean`](lean/GreenTao/KernelCert.lean) reads the files and does not have to be trusted.

## Verified with `native_decide`

The hypothesis of `main` consists of 302 steps, proved by 1442 certificates. Lean builds each formula itself and runs its verified checker `Std.Tactic.BVDecide.Reflect.verifyCert` on the certificate. This checker is too slow inside the kernel, so it is run as compiled code. Therefore the upper bounds also trust the Lean compiler and runtime. Each certificate adds one axiom of its own, and [`Audit.lean`](lean/Audit.lean) checks that there are no others: 3 standard axioms and 1442 from `native_decide`.

The small version, [`grt_values_small`](lean/GreenTao/Small.lean), states the values for m ≤ 15 only. It uses 140 of the 302 steps and 192 of the 1442 certificates, and [`AuditSmall.lean`](lean/AuditSmall.lean) finds 3 standard axioms and 192 from `native_decide`.

GitHub makes and checks the small version after every change. The full version is too large for GitHub's machines and was checked on one PC.

The SAT solver, the Python scripts and the certificate files do **not** have to be trusted.

## Tests

- [`NegativeTests.lean`](lean/NegativeTests.lean): intact certificates are accepted. They are rejected when the second half or one line is missing, when they are used for another step or case, when the claim is raised by one, and when the earlier statements are removed. This was run on the steps `s120`, `s170`, `s200` and on the cases `s274_1`, `s275_1`, `s275_53` of split steps: 42 tests, all as expected.
- [`verify_colourings.py`](verify/verify_colourings.py) checks all colourings without Lean.
- [`verify_small.py`](verify/verify_small.py) confirms the values for m ≤ 3 and 59 of the 302 windows by exhaustive search.
- [`VerifyAll.java`](verify/VerifyAll.java) checks all 26 values without Lean: see below.

## A second check without Lean

[`VerifyAll.java`](verify/VerifyAll.java) is a separate program, in another language. It builds the 1442 formulas itself from Section 4 of the [proof](PROOF.md), and checks the certificates with a checker of its own. It does not use Lean, its libraries, its compiler or the SAT solver. On 28 December 2026 it accepted all 1442 certificates, 250 million lines, in five minutes. The 1044 certificates for m ≤ 24 were made twice on the same PC, with identical SHA-256 sums; the 398 new ones for m = 25 were made once.

Its limits: it is an ordinary program, not a proved one. It was written by the same project, and it checks the same certificates, which come from one SAT solver. It reads the table, the colourings and the split into cases as data. The argument that connects windows to the values is the one in Sections 2 and 4 of the proof.

## Not in Lean

- The explanation in Section 3 of the proof (classes modulo 6). The formal proof does not need it.
- Who published which value first.
