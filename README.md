# The Green–Tao numbers grt(2^m; 3,3) for m ≤ 24, proved in Lean

Take the first $`n`$ primes, leave out any $`m`$ of them, and colour the others red and blue. For which $`n`$ can you avoid three evenly spaced primes of one colour, such as 3, 5, 7 or 5, 11, 17? By the Green–Tao theorem this must fail for large $`n`$. The first $`n`$ where it fails is the Green–Tao number $`\mathrm{grt}(2^m;3,3)`$. Oliver Kullmann introduced these numbers in 2010 ([arXiv:1004.0653](https://arxiv.org/abs/1004.0653)).

**Theorem.** For $`m=0,1,\dots,24`$ the values are:

| m | value | first published, as far as we know |
| :-- | :-- | :-- |
| 0 – 6 | 23, 31, 39, 41, 47, 53, 55 | Kullmann, 2010 |
| 7 – 10 | 60, 62, 67, 71 | [Loop](https://doi.org/10.5281/zenodo.24641243), November 2026 |
| 11 – 20 | 73, 82, 83, 86, 88, 92, 96, 99, 101, 103 | [Bentley](https://doi.org/10.5281/zenodo.25662991), 26 December 2026 |
| 21 – 24 | **105, 111, 113, 115** | here |

Kullmann had already predicted 73, 82, 83 and 86, and Loop had reported 73 and 82 as unconfirmed. We looked for the last four values on arXiv, Zenodo, GitHub, GitLab and OEIS on 27 December 2026 and did not find them. We also did not find a Lean proof of any upper bound in this row. If you know an earlier source, please open an issue.

**In Lean.** All 25 values are one theorem, stated with Mathlib's primes:

```lean
theorem Grt.Row.grt_values : ∀ m ≤ 24,
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} (values.getD m 0)
```

**Idea.** Three evenly spaced primes above 3 always lie in the same class modulo 6. So the primes $`6k+1`$ and $`6k+5`$ can be treated separately, and only the prime 3 connects them. This is Duncan Bentley's idea. Here the two classes and the 3 are put into one list, …, 19, 13, 7, **3**, 5, 11, 17, …, and the proof is a table of 276 statements about blocks of this list: "this block needs at least $`w`$ removals". Each statement is proved from the shorter ones before it.

**An example to check by hand (m = 0).** The first 22 primes, up to 79, can be split like this:

- red: 2, 3, 5, 17, 19, 37, 41, 43, 47, 59, 61, 73
- blue: 7, 11, 13, 23, 29, 31, 53, 67, 71, 79

With the next prime, 83, it is no longer possible. So the value for $`m=0`$ is 23.

- [Complete proof](PROOF.md)
- [What Lean verifies, and what it trusts](LEAN_REVIEW.md)
- [Lean code](lean/GreenTao)
- [Check of all 25 colourings](verify/verify_colourings.py), independent of Lean
- [Exhaustive check of small cases](verify/verify_small.py), independent of Lean and of the SAT solver
- [Production of the impossibility proofs](certificates/make.py)

## Status

| | |
| :-- | :-- |
| Lower bounds (colourings) | 🟢 verified in the Lean kernel, standard axioms only |
| Upper bounds (impossibility) | 🟡 verified in Lean with `native_decide`, which also trusts the Lean compiler |
| Independent expert review | none yet |

## Reproduce

Quick checks, about a minute; Python needs only the standard library:

```sh
python3 verify/verify_colourings.py
python3 verify/verify_small.py
```

The general theorems and the lower bounds:

```sh
cd lean && lake exe cache get && lake build && lake env lean AuditCore.lean
```

The upper bounds. This makes 1044 proof files (30 GB) with the SAT solver that ships with Lean, and then checks them in Lean. It needs about 70 GB of free disk space. On a 12-thread PC it took about 50 minutes. Lean checks several files at once, and the largest needs 4 GB of memory; with less than 48 GB, set `LEAN_NUM_THREADS=4` for the second line.

```sh
python3 certificates/make.py
cd lean && lake build GreenTao.Row && lake env lean Audit.lean
```

The proof files are too large for this repository; [their SHA-256 sums](certificates/sha256.txt) are listed. For a quick test, `make.py --steps 200` makes the proofs of the first 200 of the 276 steps and prints the command that checks them; both take about two minutes. Lean is pinned to 4.37.1 with Mathlib v4.37.1.

## Credits

The numbers and the first values are due to Oliver Kullmann, the values for m = 7, …, 10 to Loop, and the values up to m = 20 and the separation modulo 6 to Duncan Bentley. The SAT solver is [CaDiCaL](https://github.com/arminbiere/cadical) by Armin Biere and others; Lean's verified checker for its proofs comes from `bv_decide`.

I chose this problem and directed the work. Most of the solution is due to Anthropic's Claude: it wrote the programs, the Lean code and the text, and ran the computations.

Corrections are welcome: please open an issue.
