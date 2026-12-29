"""Generate the integer witnesses for the formal 72-bar proof.

Python 3.10+, standard library only. Pass the output filename, or use
the default cuts.txt in the current directory. All trial designs are
numerical aids. The Lean proof checks force balance and uses inequalities
that hold for arbitrary compatible trial fields.
"""

from decimal import Decimal as Real, getcontext
from pathlib import Path
import sys

getcontext().prec = 72
T = 300000000
B = 800000 * 10**12
C = [(-1, -1), (1, -1), (1, 1), (-1, 1)]

# Mass, displacement and compression weights, all times 100, followed by
# the reference design A,B,C,D from the bottom up in 0.001 square inches.
TRIALS = [
    (100, 1985, 0, [1886, 512, 100, 100, 1268, 512, 100, 100, 524, 517, 100, 100, 156, 546, 410, 570]),
    (100, 2075, 0, [1886, 512, 100, 100, 1268, 512, 100, 100, 524, 517, 100, 100, 156, 546, 391, 442]),
    (100, 2075, 0, [1886, 512, 100, 100, 1268, 512, 100, 100, 524, 517, 100, 100, 156, 546, 290, 530]),
    (100, 0, 0, [1886, 512, 100, 100, 1268, 512, 100, 100, 524, 517, 100, 100, 156, 546, 230, 460]),
    (0, 100, 0, [1620, 442, 111, 141, 1228, 563, 141, 111, 602, 563, 111, 307, 141, 563, 391, 563]),
    (0, 0, 100, [1620, 442, 111, 141, 1228, 563, 111, 111, 563, 563, 111, 307, 141, 563, 442, 563]),
    (0, 100, 0, [1990, 442, 111, 111, 1266, 563, 111, 111, 442, 563, 111, 111, 196, 563, 391, 602]),
    (0, 100, 0, [1990, 563, 111, 111, 1228, 442, 111, 111, 442, 563, 111, 111, 196, 563, 442, 563]),
    (0, 100, 0, [1800, 563, 111, 111, 1266, 442, 111, 111, 602, 563, 111, 111, 196, 563, 442, 563]),
    (100, 1905, 10, [1877, 545, 111, 111, 1178, 505, 111, 111, 666, 514, 111, 111, 196, 442, 405, 691]),
    (100, 1702, 20, [1942, 529, 111, 111, 1332, 533, 111, 111, 543, 526, 111, 111, 141, 442, 524, 601]),
    (100, 1814, 600, [1977, 518, 111, 111, 1204, 502, 111, 111, 590, 524, 111, 111, 196, 442, 299, 588]),
    (100, 1804, 400, [1932, 533, 111, 111, 1299, 511, 111, 111, 524, 551, 111, 111, 141, 442, 518, 816]),
    (100, 1890, 150, [1980, 446, 111, 111, 1315, 498, 111, 111, 567, 486, 111, 111, 141, 442, 625, 419]),
    (100, 1904, 0, [1911, 497, 111, 111, 1308, 537, 111, 111, 549, 522, 111, 111, 196, 563, 414, 509]),
    (100, 1905, 150, [1947, 501, 111, 111, 1342, 561, 111, 111, 605, 520, 111, 111, 141, 442, 417, 353]),
]


def bars():
    """Generate the signed extension rows and the material-group IDs."""
    for i in range(4):
        for k in range(18):
            j = k % 4 if k < 16 else k - 16
            x, y = C[j]
            if k < 12:
                u, v = [(x, y), (-x, y), (x, -y)][k // 4]
                tail, head = 4*(i-1) + C.index((u, v)), 4*i + j
                r = (x-u, y-v, 1)
            else:
                m = (j + (1 if k < 16 else 2)) % 4
                u, v = C[m]
                tail, head = 4*i + j, 4*i + m
                r = (u-x, v-y, 0)
            row = {3*n + a: sign*value
                   for n, sign in [(tail, -1), (head, 1)] if n >= 0
                   for a, value in enumerate(r) if value}
            kind = int(k >= 4) + int(k >= 12) + int(k >= 16)
            yield row, 4*i + kind, sum(x*x for x in r)


ROWS = list(bars())


def loading(two):
    f, g = [0]*48, [0]*48
    if two:
        f[38::3] = g[38::3] = [-1]*4
        g[26:36:3] = [1]*4
    else:
        f[36:39] = [1, 1, -1]
        g[36:38] = [1, 1]
    return f, g


def trial_solutions(areas, two):
    """Solve the two normalized systems for (g + f)/2 and (g - f)/2."""
    f, g = loading(two)
    m = [[Real(0)]*48 + [Real(x+y)/2, Real(y-x)/2] for x, y in zip(f, g)]
    coeff = []
    for row, group, n in ROWS:
        w = Real(areas[group]) / (1000*n*Real(n).sqrt())
        coeff.append(w)
        for j, a in row.items():
            for k, b in row.items():
                m[j][k] += w*(a*b)
    for i, row in enumerate(m):
        assert row[i] > 0
        for j in range(i+1, 48):
            if m[j][i]:
                r = m[j][i]/row[i]
                for k in range(i+1, 50):
                    m[j][k] -= r*row[k]
    def solve(k):
        z = [Real(0)] * 48
        for i in range(47, -1, -1):
            z[i] = (m[i][k]-sum(m[i][j]*z[j] for j in range(i+1,48)))/m[i][i]
        return z
    y, e = solve(48), solve(49)
    dual = [w * sum(k*e[j] for j,k in r.items())
            for (r,_,_),w in zip(ROWS,coeff)]
    return y, dual


def forces(dual, two):
    """Round the 24 horizontal forces, then balance the other 48 exactly."""
    f, g = loading(two)
    original = [(y-x)*B*T//2 for x,y in zip(f,g)]
    residual = original.copy()
    out = [0]*72
    def insert(idx, value):
        out[idx] = value
        for j, k in ROWS[idx][0].items():
            residual[j] -= k*value
    for i in reversed(range(4)):
        for j in range(12, 18):
            k = 18*i + j
            insert(k, round(dual[k]*B*T))
        for j, (x,y) in enumerate(C):
            base, k = 12*i+3*j, 18*i+j
            assert residual[base]%2 == residual[base+1]%2 == 0
            insert(k+4, residual[base]//(2*x))
            insert(k+8, residual[base+1]//(2*y))
            insert(k, residual[base+2])
    assert residual == [0]*48
    assert all(sum(ROWS[k][0].get(j,0)*a for k,a in enumerate(out))
               == original[j] for j in range(48))
    assert max(abs(q-round(s*B*T)) for q,s in zip(out,dual)) < 1000
    return out


def trial_base(y):
    # Retain the in-plane coefficients r,p,q and the vertical twist z.
    # The per-option corrections for uniform shear, bending and vertical
    # translation are computed separately by the Lean program.
    base, R, P = [], [], []
    pp = rr = 0
    for i in range(4):
        t = y[12*i:12*i+12]
        p,q,r,z = [round(v*T/4) for v in [
            sum(x*t[3*j] for j,(x,y0) in enumerate(C)),
            sum(y0*t[3*j] for j,(x,y0) in enumerate(C)),
            sum(x*y0*t[3*j] for j,(x,y0) in enumerate(C)),
            sum(x*y0*t[3*j+2] for j,(x,y0) in enumerate(C))]]
        for x,y0 in C:
            base += [p*x+q*y0+r*x*y0, p*y0+q*x+r*x*y0, z*x*y0]
        R.append(2*(r+rr))
        P.append(2*(p+pp))
        pp, rr = p, r
    return base+R+P


def witness(areas, two):
    y, dual = trial_solutions(areas, two)
    return forces(dual, two) + trial_base(y)


EXTRA = [(0, 100, 0, [1800,563,111,111,1228,442,111,111,442,563,111,111,196,563,391,785])]


def make(trials=TRIALS):
    for m, l, s, areas in trials:
        ints = [m,l,s] + witness(areas,False) + witness(areas,True)
        assert len(ints) == 259
        yield ' '.join(map(str,ints)) + '\n'


if __name__ == '__main__':
    out = Path(sys.argv[1] if len(sys.argv)>1 else 'cuts.txt')
    out.write_bytes(''.join(make()).encode('ascii'))
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_bytes(''.join(make(EXTRA)).encode('ascii'))
