# Proof

## 1. The statement

For a number $`m\ge 0`$, let $`\mathrm{grt}(2^m;3,3)`$ be the least $`n`$ with the following property. However the first $`n`$ primes are coloured with $`m+2`$ colours, one of the first $`m`$ colours contains two primes, or one of the last two colours contains three primes in arithmetic progression. (Two different numbers always form a progression with two terms.)

**Theorem.** For $`m=0,1,\dots,25`$ the values are

23, 31, 39, 41, 47, 53, 55, 60, 62, 67, 71, 73, 82, 83, 86, 88, 92, 96, 99, 101, 103, 105, 111, 113, 115, 119.

## 2. Leaving out primes

Each of the first $`m`$ colours can be used at most once. So a good colouring is the same as this: leave out at most $`m`$ of the first $`n`$ primes and split the others into a red and a blue set, both without a 3-term progression.

For a finite set $`Q`$ of numbers let $`\mathrm{need}(Q)`$ be the least number of members that must be left out so that the rest splits in this way. Clearly $`\mathrm{need}(Q)\le\mathrm{need}(Q')`$ for $`Q\subseteq Q'`$. If $`P_n`$ is the set of the first $`n`$ primes, then

```math
\mathrm{grt}(2^m;3,3)=\min\{\,n : \mathrm{need}(P_n)>m\,\}.
```

So the value $`N`$ for $`m`$ is proved by two facts:

- **lower bound:** a red and a blue set that cover all but at most $`m`$ of the first $`N-1`$ primes;
- **upper bound:** some $`Q\subseteq P_N`$ with $`\mathrm{need}(Q)\ge m+1`$.

## 3. Two classes modulo 6

This idea is due to Duncan Bentley. It explains why the computation is feasible. The formal proof does not use it as a fact.

Let $`x<y<z`$ be primes in progression, so $`x+z=2y`$. The prime 2 cannot occur, for parity reasons. If $`x>3`$, all three are $`\pm1`$ modulo 6. If $`x\not\equiv y \pmod 6`$, then $`z=2y-x`$ is divisible by 3, which is impossible. So $`x,y,z`$ lie in the same class modulo 6. The only progressions that meet both classes are $`3,\;p,\;2p-3`$.

Let $`A(a)`$ be the need of the first $`a`$ primes of the form $`6k+1`$, and $`B(b)`$ the need of the first $`b`$ primes of the form $`6k+5`$. If $`P_n`$ contains $`a`$ and $`b`$ of them, then

```math
A(a)+B(b)\;\le\;\mathrm{need}(P_n)\;\le\;A(a)+B(b)+1 ,
```

because leaving out 3 separates the classes. So one needs $`A`$, $`B`$, and in some cases the answer to one more question: does 3 cost an extra prime?

## 4. One chain, many windows

Write the odd primes as one list: the primes $`6k+1`$ in descending order, then 3, then the primes $`6k+5`$ in ascending order.

```math
\dots,\,31,\,19,\,13,\,7,\;\;3,\;\;5,\,11,\,17,\,23,\dots
```

A *window* is a block of consecutive members of this list. A window to the left of 3 belongs to the first class, a window to the right belongs to the second, and a window around 3 joins the two. The proof is a table of 302 statements of the form

> the window that starts at position $`p`$ and has length $`l`$ needs at least $`w`$ removals.

They are proved in the order of the table: first the 276 statements for m ≤ 24, then 26 more for m = 25, each time short windows first. For one window $`Q`$ with claim $`w=t+1`$, a propositional formula is written down:

- each member is red, blue or left out;
- no 3-term progression in $`Q`$ is entirely red or entirely blue;
- counters $`s_{i,j}`$: at least $`j`$ of the first $`i`$ members are left out; and at most $`t`$ in total;
- **earlier statements:** if a window inside $`Q`$, from place $`p`$ with length $`l`$, is known to need $`w'`$ removals, then $`s_{p,j}`$ implies $`s_{p+l,\,j+w'}`$;
- one chosen member is not blue. This is allowed because red and blue can be exchanged.

A splitting of $`Q`$ with at most $`t`$ removals would satisfy the formula. A SAT solver finds that the formula has no solution and writes a proof of this. So $`Q`$ needs at least $`t+1`$ removals.

The earlier statements are what makes this work: a long window inherits almost everything from the shorter ones.

**Cases.** The 21 hardest statements are split. Three, four or five members that lie in many progressions are fixed as red, blue or left out in all 27, 81 or 243 ways, and each case is refuted separately. In total there are 1442 refutations.

## 5. Reading off the values

For each $`m`$ the table contains a window that lies inside $`P_N`$ and needs at least $`m+1`$ removals. Here $`a`$ and $`b`$ count its members of the form $`6k+1`$ and $`6k+5`$.

| m | value N | N-th prime | a | b | removals needed |
| --: | --: | --: | --: | --: | --: |
| 0 | 23 | 83 | 10 | 11 | 1 |
| 1 | 31 | 127 | 14 | 15 | 2 |
| 2 | 39 | 167 | 18 | 19 | 3 |
| 3 | 41 | 179 | 18 | 21 | 4 |
| 4 | 47 | 211 | 22 | 22 | 5 |
| 5 | 53 | 241 | 25 | 25 | 6 |
| 6 | 55 | 257 | 25 | 28 | 7 |
| 7 | 60 | 281 | 26 | 31 | 8 |
| 8 | 62 | 293 | 28 | 32 | 9 |
| 9 | 67 | 331 | 31 | 34 | 10 |
| 10 | 71 | 353 | 31 | 36 | 11 |
| 11 | 73 | 367 | 34 | 37 | 12 |
| 12 | 82 | 421 | 39 | 41 | 13 |
| 13 | 83 | 431 | 39 | 42 | 14 |
| 14 | 86 | 443 | 39 | 43 | 15 |
| 15 | 88 | 457 | 42 | 44 | 16 |
| 16 | 92 | 479 | 42 | 47 | 17 |
| 17 | 96 | 503 | 44 | 49 | 18 |
| 18 | 99 | 523 | 46 | 49 | 19 |
| 19 | 101 | 547 | 48 | 50 | 20 |
| 20 | 103 | 563 | 48 | 53 | 21 |
| 21 | 105 | 571 | 49 | 54 | 22 |
| 22 | 111 | 607 | 52 | 57 | 23 |
| 23 | 113 | 617 | 53 | 58 | 24 |
| 24 | 115 | 631 | 55 | 58 | 25 |
| 25 | 119 | 653 | 56 | 61 | 26 |

The matching colourings of the first $`N-1`$ primes are listed as `wit` in [`RowDefs.lean`](lean/GreenTao/RowDefs.lean).
