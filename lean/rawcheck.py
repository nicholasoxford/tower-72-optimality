"""Cross-check of the formal certificate, standard library only.

Run after placing create_cuts.py and cuts.txt together in this directory.
This program implements the same test predicates independently of Lean.
"""
from create_cuts import ROWS, loading, T, B, C
from pathlib import Path
import sys

if not __debug__: raise RuntimeError('Enable assertions')
Q = 10**12
five, two = 2236067977499, 1414213562373
assert five**2 < 5*Q*Q < (five+1)**2
assert two**2 < 2*Q*Q < (two+1)**2
factor = 800*T*T
radix = factor*100*1000*1000
nominal_cap = 130200*Q + 102288*(five+1) + 21504*(two+1)
catalog = [111,141,196,250,307,391,442,563,602,766,785,994,1000,1228,1266,1457,1563,1620,1800,1990,2130,2380,2620,2630,2880,2930,3090,3130,3380,3470,3550,3630,3840,3870,3880,4180,4220,4490,4590,4800,4970,5120,5740,7220,7970,8530,9300,10850,11500,13500,13900,14200,15500,16000,16900,18800,19900,22000,22900,24500,26500,28000,30000,33500]
ab = [(a,b) for a in catalog for b in catalog]
single = [(a,0) for a in catalog]
dom = [ab,single,single]*4


def parse(row, second, wide):
    j = 131 if second else 3
    F, base, R, P = row[j:j+72], row[j+72:j+120], row[j+120:j+124], row[j+124:j+128]
    f, g = loading(second)
    loads = [x+y for x,y in zip(f,g)]
    assert all(2*sum(F[k]*r.get(j,0) for k,(r,_,_) in enumerate(ROWS)) == B*T*(g[j]-f[j])
               for j in range(48))
    E = [sum(s*base[i] for i,s in r.items()) for r,_,_ in ROWS]
    budget = B*T*((6000000000 if second else (5000200000 if wide else 5000000000))-sum(x*y for x,y in zip(base,loads)))
    return budget, (second,F,R,P,E)


def comp(data,k,kind,a,b):
    second,F,R,P,E = data
    n = 18*k
    total = 0
    if kind==0:
        aa, bb = 10**9*a, 89442719*b
        h = (4*T if k==3 else 2*T) if second else T//2
        m = 0 if second else 2*(3-k)
        w = -(m*T*Q+8*bb*R[k])//(8*(aa+bb))
        v = -(h*Q+8*bb*P[k])//(4*aa+8*bb)
        s = ((0 if second else T*Q//(8*bb))-w)//2
        total = B*T*((-4*v*(1+int(k==3))) if second else 4*(s-(3-k)*w)-v+2*w)
        for i, (x,y) in enumerate(C):
            z = v+w*(x+y)
            total -= (800*a*Q)*(E[n+i]+z)**2 - ((-F[n+i]**2)//(800*a*Q))
            for idx,xx in [(n+4+i,x),(n+8+i,y)]:
                total -= 32*b*(five+1)*(E[idx]+z+2*s*xx)**2 - ((-F[idx]**2)//(32*b*five))
    else:
        indices = range(n+12,n+16) if kind==1 else range(n+16,n+18)
        low, high = (100*a*Q,100*a*Q) if kind==1 else (25*a*two,25*a*(two+1))
        for i in indices:
            total -= high*E[i]**2 - ((-F[i]**2)//low)
    return total


def setup(row,domains,wide,prune=False):
    mhi = 389458*Q if wide else nominal_cap
    assert len(row) == 259 and min(row[:3]) >= 0
    mu,lam,tau=row[:3]
    b1,c1 = parse(row,False,wide)
    b2,c2 = parse(row,True,wide)
    bud = (mu*factor*mhi + lam*b1 + tau*b2)//radix
    tables = []
    for j,domain in enumerate(domains):
        k,kind=3-j//3,j%3
        costs=[]
        for a,b in domain:
            mass = [24*a*Q+48*b*five,48*a*Q,24*a*two][kind]
            cost = mu*factor*mass
            if lam: cost += lam*comp(c1,k,kind,a,b)
            if tau: cost += tau*comp(c2,k,kind,a,b)
            costs.append(cost//radix)
        low = min(costs)
        bud -= low
        tables.append([v-low for v in costs])
    if prune:
        return [[ab for ab,v in zip(d,t) if v<=bud] for d,t in zip(domains,tables)]
    return bud,tables


def test(rows,wide):
    print('Relaxed window' if wide else 'Nominal optimum')
    domains = setup(rows[0],dom,wide,True)
    budgets,tabs=zip(*(setup(row,domains,wide)for row in rows))
    groups=[]
    for i,domain in enumerate(domains):
        table=[(o,v) for o,v in zip(domain,zip(*(t[i]for t in tabs))) if all(x<=y for x,y in zip(v,budgets))]
        groups.append(sorted(table,key=lambda p:p[1][0]))
    print('Filter', [len(t)for t in domains], 'all', [len(t)for t in groups],flush=True)
    nodes=[0]*13
    def dfs(d,slack):
        i=len(d)
        nodes[i]+=1
        if i==12:
            yield d
            return
        for o,v in groups[i]:
            if v[0]>slack[0]: break
            if all(x<=y for x,y in zip(v,slack)):
                yield from dfs(d+[o],tuple(y-x for x,y in zip(v,slack)))
    survivors=list(dfs([],budgets))
    print('Visits',nodes)
    print('Survivors',survivors)
    expect=[]
    for i in (1,2,3):
        w=[(196,563),(391,0),(563,0),(563,563),(111,0),(111,0),(1228,563),(111,0),(111,0),(1990,563),(111,0),(111,0)]
        w[3*(4-i)] = (w[3*(4-i)][0],442)
        expect.append(w)
    if wide:
        for i in (1,2,3):
            r=[(196,563),(442,0),(602,0),(563,563),(111,0),(111,0),(1266,563),(111,0),(111,0),(1800,563),(111,0),(111,0)]
            r[3*(4-i)] = (r[3*(4-i)][0],442)
            expect.append(r)
        expect.append([(196,563),(442,0),(563,0),(602,563),(111,0),(111,0),(1266,442),(111,0),(111,0),(1800,563),(111,0),(111,0)])
    assert sorted(survivors)==sorted(expect)
    print(sum(nodes[:-1]),'internal nodes and',nodes[-1],'surviving assignments.')


if __name__=='__main__':
    def read(path):
        return [list(map(int,line.split())) for line in Path(path).read_text().splitlines()]
    rows=read(sys.argv[1] if len(sys.argv)>1 else 'cuts.txt')
    assert len(rows)==16
    test(rows,False)
    extra=read(sys.argv[2] if len(sys.argv)>2 else 'extra_cut.txt')
    assert len(extra)==1
    test(rows+extra,True)
