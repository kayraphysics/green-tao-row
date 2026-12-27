#!/usr/bin/env python3
"""Small cases by exhaustive search, independent of Lean and of the SAT solver; standard library only.

1. The values for m <= 3, computed directly from the definition.
2. Short windows of the table in lean/GreenTao/RowDefs.lean: the claimed number of deletions is really needed."""
import verify_colourings as v


def colourable(q, t):
    """Can q lose at most t members and be split into two sets without 3-term progressions?"""
    q = sorted(q)

    def ok(s, x):       # x is larger than all members of s
        return not any(2 * y - x in s for y in s)

    def go(i, red, blue, t):
        if i == len(q):
            return True
        x = q[i]
        if ok(red, x) and go(i + 1, red | {x}, blue, t):
            return True
        if ok(blue, x) and (red or blue) and go(i + 1, red, blue | {x}, t):
            return True
        return t > 0 and go(i + 1, red, blue, t - 1)
    return go(0, frozenset(), frozenset(), t)


print()
for m in range(4):
    n = 1
    while colourable(v.primes[:n], m):
        n += 1
    assert n == v.VALUES[m], (m, n)
    print(f"exhaustive search: m = {m}, value {n}")
count = 0
for p, length, need, _ in v.table:
    if length <= 26 and need <= 3:
        assert not colourable(v.chain[p:p + length], need - 1), (p, length, need)
        count += 1
print(f"exhaustive search: {count} of the {len(v.table)} windows are confirmed")
