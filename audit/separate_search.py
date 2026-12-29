"""A separate, unfloored replay of the 72-bar necessary inequalities.

Use Python 3.10+ without -O. Give the path to an extracted v1.0.0 repository.
Inputs are the manuscript's catalog and the 17 certificate rows. The code
imports no project module. Coordinate rows and mode projection matrices
are constructed directly. No primal vector or Lean output drives the search.
"""

import re
import sys
from itertools import product
from math import isqrt, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 audit/separate_search.py PATH_TO_DISTRIBUTION")
root = Path(sys.argv[1]).resolve()
paper = (root / "paper/Tower-72-Preprint.tex").read_text()
catalog = [
    int(s)
    for ln in paper.splitlines()
    if ln.count("&") == 7
    for s in re.findall(r"\d+", ln)
]
assert len(catalog) == len(set(catalog)) == 64 and min(catalog) > 0
cuts = [
    list(map(int, line.split()))
    for n in ["cuts.txt", "extra_cut.txt"]
    for line in (root / "lean" / n).read_text().splitlines()
]
assert len(cuts) == 17 and all(len(row) == 259 and min(row[:3]) >= 0 for row in cuts)
Q = 10**12
T = 300_000_000
unit = 800_000 * Q * T
K = 800 * T * T
corners = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
nodes = [(x, y, z) for z in range(5) for x, y in corners]
free = range(48)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def subtract(p, q):
    return tuple(x - y for x, y in zip(p, q, strict=True))


# Record segment endpoints in the storage order of the 72 dual forces.
def segments():
    for i in range(0, 16, 4):
        for sx, sy in [(1, 1), (-1, 1), (1, -1)]:
            for j, (x, y) in enumerate(corners):
                yield i + corners.index((sx * x, sy * y)), i + j + 4
        for j in range(4):
            yield i + 4 + j, i + 4 + (j + 1) % 4
        yield i + 4, i + 6
        yield i + 5, i + 7


edges = list(segments())
assert len({tuple(sorted(e)) for e in edges}) == 72
R = []
groups = [[] for _ in range(12)]
square = []
for h, (tail, head) in enumerate(edges):
    r = subtract(nodes[head], nodes[tail])
    n = dot(r, r)
    square.append(n)
    g = 3 * (nodes[head][2] - 1) + {1: 0, 5: 0, 4: 1, 8: 2}[n]
    groups[g].append(h)
    R.append(
        tuple(r[j % 3] * ((j // 3 + 4 == head) - (j // 3 + 4 == tail)) for j in free)
    )
assert list(map(len, groups)) == [12, 4, 2] * 4


# Columns of the local field in Eq. (10) and dependence on the three free parameters.
def field(level, s, alpha, z):
    values = []
    for x, y, j in nodes[4:]:
        w = s - (j - level) * alpha
        values.extend((w, w, z + alpha * (x + y)) if j >= level else (0, 0, 0))
    return values


modes = [[field(i, 1, 0, 0), field(i, 0, 1, 0), field(i, 0, 0, 1)] for i in range(1, 5)]
proj = []
for i, basis in enumerate(modes):
    table = [tuple(dot(row, e) for e in basis) for row in R]
    assert [h for h, a in enumerate(table) if any(a)] == groups[3 * i]
    proj.append(table)
loads = [[0] * 36 + [1, 1, -1] + [0] * 9, [0] * 36 + [0, 0, -1] * 4]
gauges = [[0] * 36 + [1, 1] + [0] * 10, [0] * 24 + [0, 0, 1] * 4 + [0, 0, -1] * 4]


def unpack(chunk, c):
    p, y = chunk[:72], chunk[72:120]
    for j in free:
        assert 2 * sum(r[j] * q for r, q in zip(R, p)) == unit * (
            gauges[c][j] - loads[c][j]
        )
    work = [unit * (g + f) for g, f in zip(gauges[c], loads[c])]
    return (
        p,
        [dot(r, y) for r in R],
        chunk[120:124],
        chunk[124:],
        dot(work, y),
        [[dot(work, e) for e in basis] for basis in modes],
    )


data = [(row[:3], unpack(row[3:131], 0), unpack(row[131:], 1)) for row in cuts]
print(
    "Checked dual balance at 17 x 2 x 48 coordinates and locality on every member.",
    flush=True,
)


# Direct matrix projection of a correction. The field can be arbitrary.
# The parameters here follow the encoding convention in Cuts.lean.
def correct(c, i, a, b, rr, pp):
    u = 10**9 * a
    v = 89442719 * b
    m = 2 * (3 - i) if c == 0 else 0
    h = T // 2 if c == 0 else (4 if i == 3 else 2) * T
    alpha = -(m * T * Q + 8 * v * rr[i]) // (8 * (u + v))
    z = -(h * Q + 8 * v * pp[i]) // (4 * u + 8 * v)
    s = ((T * Q // (8 * v) if c == 0 else 0) - alpha) // 2
    return s, alpha, z


# Lengths in grid units, computed with directed integer bounds.
# k/Q per section code equals 800 sqrt(n)/n^2 for squared length n.
# For diagonals this brackets sqrt(8) directly. The original uses
# twice the bounds for sqrt(2). Both enclosures point outwards.
lower = {n: isqrt(Q * Q * n) for n in set(square) | {2}}
upper = {n: x + int(x * x < Q * Q * n) for n, x in lower.items()}


def row_value(q, opt):
    # Work with group mass in units of 1/(1000 Q) lbm. Each member
    # contributes 0.1 * (60 sqrt(n)) * (code / 1000) lbm.
    i, k = divmod(q, 3)
    props = []
    mass = 0
    for e in groups[q]:
        n = square[e]
        code = opt[int(n == 5)]
        mass += 6 * code * lower[n]
        lo = 800 * code * lower[n] // (n * n)
        hi = (800 * code * upper[n] + n * n - 1) // (n * n)
        assert lo > 0 and lo**2 * n**3 <= (800 * code * Q) ** 2 <= hi**2 * n**3
        props.append((e, lo, hi))
    result = []
    for ws, one, two in data:
        value = ws[0] * K * mass
        for c, (p, y, rr, pp, _ywork, work) in enumerate([one, two]):
            if not ws[c + 1]:
                continue
            if k == 0:
                s, alpha, z = correct(c, i, *opt, rr, pp)
                cost = dot(work[i], (s, alpha, z))
            else:
                cost = 0
            for e, lo, hi in props:
                ext = y[e]
                if k == 0:
                    ps, pa, pz = proj[i][e]
                    ext += ps * s + pa * alpha + pz * z
                cost -= hi * ext * ext + (p[e] ** 2 + lo - 1) // lo
            value += ws[c + 1] * cost
        # Keep exact signed integers, without division by the scoring radix.
        result.append(value)
    return tuple(result)


def limits(wide):
    maxmass = 389458 * Q if wide else 130200 * Q + 21504 * upper[2] + 102288 * upper[5]
    d = 250010 if wide else 250000
    H = unit * T * 200 * d // 3_000_000
    assert H * 3_000_000 == unit * T * 200 * d
    # The windows use 16 and 17 components of the same cost vector.
    return tuple(
        mu * K * maxmass + lam * (H - one[4]) + tau * (unit * T * 20 - two[4])
        for (mu, lam, tau), one, two in data[: 16 + wide]
    )


domains = []
for q in range(12):
    choices = product(catalog, repeat=2) if q % 3 == 0 else [(x,) for x in catalog]
    domains.append([(o, row_value(q, o)) for o in choices])
assert prod(map(len, domains)) == 2**96
print(
    "Recomputed scores from geometry for all",
    sum(map(len, domains)),
    "options for each of 17 rows.",
    flush=True,
)


def retain(cap, domains):
    # Every passing choice can be completed using costs at least the sum
    # of the other groups' minima. Enforce this for every row to a fixed point.
    while True:
        mins = [
            tuple(min(o[1][j] for o in d) for j in range(len(cap))) for d in domains
        ]
        slack = subtract(cap, tuple(map(sum, zip(*mins))))
        if min(slack) < 0:
            return None
        shrunk = []
        for d, m in zip(domains, mins):
            ceil = [x + y for x, y in zip(slack, m)]
            v = [
                o
                for o in d
                if all(x <= y for x, y in zip(o[1][: len(cap)], ceil, strict=True))
            ]
            if not v:
                return None
            shrunk.append(v)
        if all(len(x) == len(y) for x, y in zip(domains, shrunk)):
            return shrunk
        domains = shrunk


def visit(cap, domains):
    global visited
    visited += 1
    d = retain(cap, domains)
    if not d:
        return
    active = [q for q, g in enumerate(d) if len(g) > 1]
    if not active:
        assert all(sum(x[0][1][j] for x in d) <= b for j, b in enumerate(cap))
        yield tuple(sum((g[0][0] for g in d), ()))
        return
    # Unlike the roof-first traversal, branch on the smallest remaining
    # domain. The branches are disjoint and exhaust that domain.
    pivot = min(active, key=lambda q: len(d[q]))
    for value in d[pivot]:
        yield from visit(cap, d[:pivot] + [[value]] + d[pivot + 1 :])


# Independent expected list from the paper's Table 2 in base-to-roof order.
def prescribed(family, j):
    post = {
        "W": [1990, 1228, 563, 196],
        "R": [1800, 1266, 563, 196],
        "T": [1800, 1266, 602, 196],
    }[family]
    return tuple(
        x
        for i in range(4)
        for x in (
            post[i],
            442 if i == j - 1 else 563,
            111 if i < 3 else 391 if family == "W" else 442,
            111 if i < 3 else 602 if family == "R" else 563,
        )
    )


for w in [0, 1]:
    cap = limits(w)
    print(
        ["Nominal", "Extended"][w],
        len(cap),
        "constraints. Domain sizes after fixed-point filtering:",
        list(map(len, retain(cap, domains))),
        flush=True,
    )
    visited = 0
    got = list(visit(cap, domains))
    expect = {
        prescribed(f, j): f + str(j) for f in ("WR" if w else "W") for j in [1, 2, 3]
    }
    if w:
        expect[prescribed("T", 2)] = "T"
    assert len(got) == len(expect) and set(got) == set(expect)
    print(
        visited,
        "domain states examined. Survivors:",
        sorted(expect[g] for g in got),
        flush=True,
    )
print("PASS for both mass windows, using unfloored bounds and adaptive branching.")
