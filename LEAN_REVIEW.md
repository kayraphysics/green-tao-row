# What Lean verifies

**The whole theorem is stated and proved in Lean**, from the definition to all 25 values. The upper bounds use `native_decide`, so they rest on more than the Lean kernel. This page says on what.

## The statement

```lean
def Good {m : ℕ} (n : ℕ) (k : Fin m → ℕ) (col : ℕ → Fin m) : Prop :=
  ∀ c : Fin m, ∀ a d : ℕ, 0 < d → ¬ ∀ j < k c, ∃ i < n, nth Nat.Prime i = a + j * d ∧ col i = c

def kk (m : ℕ) (c : Fin (m + 2)) : ℕ := if c.val < m then 2 else 3

theorem grt_values : ∀ m ≤ 24,
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} (values.getD m 0)
```

`col i` is the colour of the prime number `i` (counted from 0), `kk m` gives the forbidden lengths 2, …, 2, 3, 3, and `Good` says that no colour `c` contains a progression with `kk m c` terms. To trust the result you need to read these definitions and `values`; `Nat.Prime`, `Nat.nth` and `IsLeast` are Mathlib's.

## Verified with the standard axioms only

| Lean theorem | [Proof](PROOF.md) |
| :-- | :-- |
| [`not_good_of_need`](lean/GreenTao/Bridge.lean), `good_of_valid`, `isLeast_of` | Section 2: from colourings to leaving out primes, and back |
| [`need_of_unsat`](lean/GreenTao/Window.lean) | Section 4: if the formula has no solution, the window needs at least `t + 1` removals |
| [`need_of_unsat_cubes`](lean/GreenTao/Cubes.lean), `step_of_cases` | Section 4: the same with a split into cases |
| [`claims_of_steps`](lean/GreenTao/Chain.lean) | Section 4: all steps together prove the table |
| [`PL_check`](lean/GreenTao/RowDefs.lean), `nth_eq` | the listed numbers are the first 115 primes |
| [`lower`](lean/GreenTao/RowDefs.lean) | all 25 lower bounds |
| [`main`](lean/GreenTao/RowDefs.lean) | all 25 values, if every step of the table holds |

[`AuditCore.lean`](lean/AuditCore.lean) checks that these use only `propext`, `Classical.choice` and `Quot.sound`.

## Verified with `native_decide`

The hypothesis of `main` consists of 276 steps, proved by 1044 certificates. Lean builds each formula itself and runs its verified checker `Std.Tactic.BVDecide.Reflect.verifyCert` on the certificate. The proofs are too long to run this checker inside the kernel, so it is run as compiled code. Therefore the upper bounds also trust the Lean compiler and runtime. Each certificate adds one axiom of its own, and [`Audit.lean`](lean/Audit.lean) checks that there are no others: 3 standard axioms and 1044 from `native_decide`.

The SAT solver, the Python scripts and the certificate files do **not** have to be trusted.

## Tests

- [`NegativeTests.lean`](lean/NegativeTests.lean): intact certificates are accepted. They are rejected when the second half or one line is missing, when they are used for another step or case, when the claim is raised by one, and when the earlier statements are removed. This was run on the steps `s120`, `s170`, `s200` and on the cases `s274_1`, `s275_1`, `s275_53` of split steps: 42 tests, all as expected.
- [`verify_colourings.py`](verify/verify_colourings.py) checks all colourings without Lean.
- [`verify_small.py`](verify/verify_small.py) confirms the values for m ≤ 3 and 59 of the 276 windows by exhaustive search. The longer windows have no check that is independent of Lean.

## Not in Lean

- The explanation in Section 3 of the proof (classes modulo 6). The formal proof does not need it.
- Who published which value first.
