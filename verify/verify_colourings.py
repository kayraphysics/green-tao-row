#!/usr/bin/env python3
"""Lower bounds, checked from the definition. Independent of Lean and of the solver; standard library only.

Reads the colourings from lean/GreenTao/RowDefs.lean. For each m, the first N - 1 primes must split into a red set, a blue
set and at most m left-over primes, with no 3-term progression in the red set or in the blue set. The left-over primes get
colours of their own, so this gives grt(2^m;3,3) >= N."""
import ast, json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(ROOT, "lean", "GreenTao", "RowDefs.lean"), encoding="utf-8") as f:
    SRC = f.read()
with open(os.path.join(ROOT, "certificates", "cases.json")) as f:
    VALUES = json.load(f)["values"]


def data(name):
    return ast.literal_eval(re.search(r"^def %s : [^\n]*:=\s*(\[.*?\])\s*\n\s*(?:/--|theorem)" % name, SRC, re.S | re.M).group(1))


def has_ap(s):
    s = set(s)
    return any(2 * y - x in s for x in s for y in s if x < y)


primes, chain, table, uses, colourings = map(data, ("PL", "C", "T", "J", "wit"))
assert primes == [p for p in range(2, primes[-1] + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
assert sorted(chain) == primes[1:]
assert [n for n, _ in uses] == VALUES and len(colourings) == len(VALUES)
for m, (n, (red, blue)) in enumerate(zip(VALUES, colourings)):
    first = set(primes[:n - 1])
    assert len(set(red)) == len(red) and len(set(blue)) == len(blue)
    assert set(red) <= first and set(blue) <= first and not set(red) & set(blue)
    assert not has_ap(red) and not has_ap(blue)
    left = len(first) - len(red) - len(blue)
    assert left <= m
    p, length, need, _ = table[uses[m][1]]      # the window that Lean uses for the upper bound
    assert need >= m + 1 and set(chain[p:p + length]) <= set(primes[:n])
    print(f"m = {m:2}: the first {n - 1:3} primes = {len(red)} red + {len(blue)} blue + {left} left over; so the value is at least {n}")
print("all colourings are correct")
