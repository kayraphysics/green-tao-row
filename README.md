# The Green–Tao numbers grt(2^m; 3,3) for m ≤ 25, proved in Lean

Take the first $`n`$ primes, leave out any $`m`$ of them, and colour the others red and blue. For which $`n`$ can you avoid three evenly spaced primes of one colour, such as 3, 5, 7 or 5, 11, 17? By the Green–Tao theorem this must fail for large $`n`$. The first $`n`$ where it fails is the Green–Tao number $`\mathrm{grt}(2^m;3,3)`$. Oliver Kullmann introduced these numbers in 2010 ([arXiv:1004.0653](https://arxiv.org/abs/1004.0653)).

![The first 118 primes: 48 red, 45 blue and 25 left out. No three evenly spaced primes have one colour.](colouring.svg)

*The first 118 primes with 25 of them left out: no three evenly spaced primes have one colour. With the next prime, 653, this is no longer possible, so the value for m = 25 is 119. [All 26 colourings](COLOURINGS.md)*

**Theorem.** For $`m=0,1,\dots,25`$ the values are:

| m | value | first published, as far as I know |
| :-- | :-- | :-- |
| 0 – 6 | 23, 31, 39, 41, 47, 53, 55 | Kullmann, 2010 |
| 7 – 10 | 60, 62, 67, 71 | [Loop](https://doi.org/10.5281/zenodo.24641243), November 2026 |
| 11 – 20 | 73, 82, 83, 86, 88, 92, 96, 99, 101, 103 | [Bentley](https://doi.org/10.5281/zenodo.25662991), 26 December 2026 |
| 21 – 25 | **105, 111, 113, 115, 119** | here |

Kullmann had already predicted 73, 82, 83 and 86, and Loop had reported 73 and 82 as unconfirmed. I looked for the last five values on arXiv, Zenodo, GitHub, GitLab and OEIS on 27 and 28 December 2026 and did not find them. I also did not find a Lean proof of any upper bound in this row. If you know an earlier source, please open an issue.

**In Lean.** All 26 values are one theorem, stated with Mathlib's primes:

```lean
theorem Grt.Row.grt_values : ∀ m ≤ 25,
    IsLeast {n : ℕ | ∀ col : ℕ → Fin (m + 2), ¬ Good n (kk m) col} (values.getD m 0)
```

**Idea.** Three evenly spaced primes above 3 always lie in the same class modulo 6. So the primes $`6k+1`$ and $`6k+5`$ can be treated separately, and only the prime 3 connects them. This is Duncan Bentley's idea. Here the two classes and the 3 are put into one list, …, 19, 13, 7, **3**, 5, 11, 17, …, and the proof is a table of 302 statements about blocks of this list: "this block needs at least $`w`$ removals". Each statement is proved from the shorter ones before it.

**An example to check by hand (m = 0).** The first 22 primes, up to 79, can be split like this:

- red: 2, 3, 5, 17, 19, 37, 41, 43, 47, 59, 61, 73
- blue: 7, 11, 13, 23, 29, 31, 53, 67, 71, 79

With the next prime, 83, it is no longer possible. So the value for $`m=0`$ is 23.

- [Complete proof](PROOF.md)
- [All 26 colourings as lists](COLOURINGS.md)
- [What Lean verifies, and what it trusts](LEAN_REVIEW.md)
- [Lean code](lean/GreenTao)
- [Check of all 26 colourings](verify/verify_colourings.py), independent of Lean
- [Exhaustive check of small cases](verify/verify_small.py), independent of Lean and of the SAT solver
- [Second check of all 26 values](verify/VerifyAll.java), independent of Lean
- [Production of the impossibility proofs](certificates/make.py)

## Status

| | |
| :-- | :-- |
| Lower bounds (colourings) | 🟢 verified in the Lean kernel, standard axioms only |
| Upper bounds (impossibility) for m ≤ 12 | 🟢 verified in the Lean kernel, standard axioms only |
| Upper bounds (impossibility) for m ≤ 25 | 🟡 verified in Lean with `native_decide`, which also trusts the Lean compiler; checked again by a [separate program](verify/VerifyAll.java) without Lean |

## Reproduce

Everything with one command. It needs Python 3.11, [Lean](https://lean-lang.org/install/) and Java 17, or later versions of Python and Java:

```sh
python3 verify/all.py --small    # the values for m ≤ 15, a few minutes
python3 verify/all.py            # all 26 values, about two hours, 120 GB of disk space, 32 GB of memory
```

The single steps:

Quick checks, about a minute; Python needs only the standard library:

```sh
python3 verify/verify_colourings.py
python3 verify/verify_small.py
```

The general theorems and the lower bounds:

```sh
cd lean && lake exe cache get && lake build && lake env lean AuditCore.lean
```

**The small version: the values for m ≤ 15.** It makes 192 proof files (0.9 GB) with the SAT solver that ships with Lean, and then checks them in Lean. On a 12-thread PC it took about two minutes. It proves the theorem `grt_values_small`, with the same method as the full version. It does not contain the values for m = 21, …, 25.

```sh
python3 certificates/make.py --small
cd lean && lake build GreenTao.Small && lake env lean AuditSmall.lean
```

**The kernel version: the values for m ≤ 12, without `native_decide`.** It proves the theorem `grt_values_kernel` with a [checker written for the Lean kernel](lean/GreenTao/Kernel.lean). It uses 105 of the proof files (0.1 GB). On a 12-thread PC the check took about 15 minutes; each file needs up to 2 GB of memory.

```sh
python3 certificates/make.py --kernel
cd lean && lake build GreenTao.KernelRow && lake env lean AuditKernel.lean
```

**The full version: all values for m ≤ 25.** This makes 1442 proof files (50 GB) with the SAT solver that ships with Lean, and then checks them in Lean. It needs about 120 GB of free disk space. On a 12-thread PC it took about two hours. Lean checks several files at once, and the largest needs 7 GB of memory; with less than 64 GB, set `LEAN_NUM_THREADS=4` for the second line.

```sh
python3 certificates/make.py
cd lean && lake build GreenTao.Row && lake lean Audit.lean
```

The proof files are too large for this repository; [their SHA-256 sums](certificates/sha256.txt) are listed. Lean is pinned to 4.37.1 with Mathlib v4.37.1.

## Credits

The numbers and the first values are due to Oliver Kullmann, the values for m = 7, …, 10 to Loop, and the values up to m = 20 and the separation modulo 6 to Duncan Bentley. The SAT solver is [CaDiCaL](https://github.com/arminbiere/cadical) by Armin Biere and others; Lean's verified checker for its proofs comes from `bv_decide`.
