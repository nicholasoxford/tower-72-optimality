"""Reconstruct the 72 members in inches and substitute Table 2 into Eq. (2).

Independent of the search, Lean code and certificate generators. A four-tuple
denotes coefficients of 1, sqrt(2), sqrt(5), sqrt(10). Use only integers and
fractions. Never round a component before testing its constraint.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
ROOT = Path(__file__).resolve().parents[1]
Q = 10**100
BASIS = (1, 2, 5, 10)
ZERO = (0, 0, 0, 0)


def scale(k, v):
    return tuple(k * a for a in v)


def add(v, w):
    return tuple(a + b for a, b in zip(v, w))


def times_root(v, r):
    out = [0] * 4
    for k, c in zip(BASIS, v):
        h = gcd(k, r)
        out[BASIS.index(k*r//h**2)] += h*c
    return tuple(out)


def bounds(v):
    lo = hi = v[0] * Q
    for r, c in zip(BASIS[1:], v[1:]):
        floor = isqrt(r * Q**2)
        lo += c * floor + min(0, c)
        hi += c * floor + max(0, c)
    return F(lo, Q), F(hi, Q)


def magnitude(v):
    a, b = bounds(v)
    return max(-a, b)


def design(name):
    # Base to roof, thousandths of one square inch.
    posts = {"W": [1990,1228,563,196], "R": [1800,1266,563,196],
             "T": [1800,1266,602,196]}[name[0]]
    braces = [563]*4
    braces[1 if name == "T" else int(name[1])-1] = 442
    edges = [111]*3 + [391 if name[0] == "W" else 442]
    diagonals = [111]*3 + [602 if name[0] == "R" else 563]
    return list(zip(posts, braces, edges, diagonals))


def members():
    points = [(x, y, z) for z in range(0, 241, 60)
              for x, y in [(-60,-60), (60,-60), (60,60), (-60,60)]]
    for i, j in combinations(range(20), 2):
        dx = tuple(b-a for a, b in zip(points[i], points[j]))
        if j < 4 or dx[2] > 60:
            continue
        if dx[2] and dx[0] and dx[1]:
            continue  # No body diagonals.
        n = sum(a*a for a in dx)
        kind, length, r = {3600: (0,60,1), 18000: (1,60,5),
                           14400: (2,120,1), 28800: (3,120,2)}[n]
        assert length**2 * r == n
        yield i, j, dx, j//4 - 1, kind, n, length, r


def rows(file):
    return [list(map(int, s.split())) for s in (ROOT/"lean"/file).read_text().splitlines()]


def substitute(areas, row, case):
    den, *nums = row
    assert len(nums) == 192 and den > 0
    v = [ZERO]*12 + [scale(F(3, 100*den), nums[i:i+4]) for i in range(0, 192, 4)]
    force = [ZERO]*60
    mass = ZERO
    max_stress = 0
    for i, j, dx, story, kind, n, length, r in bars:
        area = F(areas[story][kind], 1000)
        mass = add(mass, scale(area*length/10, times_root((1,0,0,0), r)))
        projection = ZERO
        for a, x in enumerate(dx):
            projection = add(projection, scale(x, add(v[3*j+a], scale(-1, v[3*i+a]))))
        stress = scale(F(10000, n), projection)
        max_stress = max(max_stress, magnitude(stress))
        # Nodal vector = stress * area * dx/L, where 1/L = L/n.
        axial = scale(area*length/n, times_root(stress, r))
        for a, x in enumerate(dx):
            force[3*i+a] = add(force[3*i+a], scale(-x, axial))
            force[3*j+a] = add(force[3*j+a], scale(x, axial))
    want = [0]*36 + ([5,5,-5] + [0]*9 if case == 1 else [0,0,-5]*4)
    assert force[12:] == [(k,0,0,0) for k in want]
    assert max_stress <= 25
    roof = [v[i] for i in range(48,60) if i%3 != 2]
    return mass, roof, max_stress


tex = (ROOT/"paper/Tower-72-Preprint.tex").read_text()
catalog = [int(a) for line in tex.splitlines() if line.count("&") == 7
           for a in re.findall(r"\d+", line)]
model = (ROOT/"lean/Model.lean").read_text()
assert catalog == list(map(int, re.search(r"def catalog .*:= \[(.*)\]", model)[1].split(",")))
assert len(catalog) == len(set(catalog)) == 64
bars = list(members())
assert len(bars) == 72
for i in range(4):
    assert [sum(b[3:5] == (i, k) for b in bars) for k in range(4)] == [4,8,4,2]
data = rows("witnesses.txt") + rows("extra_vectors.txt")
assert len(data) == 14
print("Design  Mass (lbm)     Peak x/y (in)       Max |stress| (ksi)   (rounded displays)")
for index, name in enumerate(["W1","W2","W3","R1","R2","R3","T"]):
    areas = design(name)
    assert all(c in catalog for story in areas for c in story)
    mass, p, s = substitute(areas, data[2*index], 1)
    mass2, q, t = substitute(areas, data[2*index+1], 2)
    target = {"W": (130200,21504,102288,0), "R": (129000,22440,102288,0),
              "T": (129936,21504,102288,0)}[name[0]]
    assert mass == mass2 == scale(F(1,1000), target)
    lo, hi = bounds(p[0])
    assert p[0] == p[1] and lo > max(map(magnitude, p[2:] + q))
    assert max(map(magnitude, p[2:] + q)) <= F(1,4)
    if name == "T":
        assert F("0.2500093498682694") < lo <= hi < F("0.2500093498682695")
    else:
        assert hi <= F(1,4)
    print(f"{name:6}  {float(bounds(mass)[0]):.8f}   {float(lo):.15f}   {float(max(s,t)):.8f}")
print("672 force equations, 1008 stress tests and 112 roof components checked.")
print("Only the two tied Case I components of T exceed 0.25 in. Both equal the switch.")
