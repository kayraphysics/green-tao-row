#!/usr/bin/env python3
"""Write COLOURINGS.md and colouring.svg from the colourings in lean/GreenTao/RowDefs.lean. Standard library only.

verify_colourings.py is run first, so nothing is written if a colouring is wrong."""
import os

from verify_colourings import ROOT, VALUES, colourings, primes

COLS, CELL, TOP, SIDE = 15, 54, 62, 20
RED, BLUE, INK, GREY = "#c8322f", "#2a6fc9", "#24292f", "#6e7781"


def split(m):
    """The first N - 1 primes for this m: all of them, red, blue, left out."""
    first = primes[:VALUES[m] - 1]
    red, blue = map(set, colourings[m])
    return first, sorted(red), sorted(blue), [p for p in first if p not in red | blue]


def mark(kind, x, y):
    if kind == "red":
        return f'<circle cx="{x}" cy="{y}" r="22" fill="{RED}"/>'
    if kind == "blue":
        return f'<rect x="{x - 21}" y="{y - 21}" width="42" height="42" rx="6" fill="{BLUE}"/>'
    return f'<circle cx="{x}" cy="{y}" r="21" fill="none" stroke="{GREY}" stroke-width="1.5" stroke-dasharray="4 4"/>'


def picture(m):
    first, red, blue, out = split(m)
    width = 2 * SIDE + COLS * CELL
    height = TOP + -(-len(first) // COLS) * CELL + 14
    text = f"The first {len(first)} primes: {len(red)} red, {len(blue)} blue, {len(out)} left out. No three evenly spaced primes have one colour."
    s = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" role="img" aria-label="{text}"'
         ' font-family="-apple-system, Segoe UI, Helvetica, Arial, sans-serif">',
         f"<title>{text}</title>", f'<rect width="{width}" height="{height}" rx="10" fill="#ffffff"/>']
    x = SIDE + CELL // 2
    for kind, label in (("red", f"{len(red)} red"), ("blue", f"{len(blue)} blue"), ("out", f"{len(out)} left out")):
        s.append(f'<g transform="translate({x} 32) scale(0.45)">{mark(kind, 0, 0)}</g>')
        s.append(f'<text x="{x + 18}" y="38" font-size="17" fill="{INK}">{label}</text>')
        x += 120
    for i, p in enumerate(first):
        x, y = SIDE + CELL // 2 + i % COLS * CELL, TOP + CELL // 2 + i // COLS * CELL
        kind = "red" if p in red else "blue" if p in blue else "out"
        s.append(mark(kind, x, y))
        s.append(f'<text x="{x}" y="{y + 6}" font-size="17" text-anchor="middle" fill="{GREY if kind == "out" else "#ffffff"}">{p}</text>')
    return "\n".join(s + ["</svg>", ""])


def listing():
    s = ["# The colourings", "",
         "For each m, this is one way to leave out at most m of the first N − 1 primes and to colour the others red and blue,"
         " so that no three evenly spaced primes have one colour. It shows that the value is at least N."
         " That N − 1 cannot be replaced by N is the hard part; see the [proof](PROOF.md).", "",
         "The lists are written by [`write_colourings.py`](verify/write_colourings.py) from the Lean file"
         " [`RowDefs.lean`](lean/GreenTao/RowDefs.lean), and checked by [`verify_colourings.py`](verify/verify_colourings.py).", ""]
    for m, n in enumerate(VALUES):
        first, *sets = split(m)
        s += [f"## m = {m}, N = {n}", "", f"The first {n - 1} primes, up to {first[-1]}:", ""]
        s += [f"- **{name} ({len(q)}):** {', '.join(map(str, q)) or 'none'}" for name, q in zip(("Red", "Blue", "Left out"), sets)]
        s.append("")
    return "\n".join(s)


for name, content in (("COLOURINGS.md", listing()), ("colouring.svg", picture(len(VALUES) - 1))):
    with open(os.path.join(ROOT, name), "w", encoding="utf-8", newline="\n") as f:
        f.write(content)
    print("written:", name)
