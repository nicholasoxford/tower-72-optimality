"""Exact solutions in Q(sqrt(2),sqrt(5)) for both loads. Python 3.10+.
(a,b,c,d,n) denotes (a+b sqrt(2)+c sqrt(5)+d sqrt(10))/n with n positive.
All residual tests are exact equalities. Square-root brackets serve only for order.
"""
from math import gcd,isqrt,lcm
from sys import argv
from itertools import product
import json
if not __debug__: raise RuntimeError("Enable assertions")
Z=(0,0,0,0,1)
def elt(a,b=0,c=0,d=0,n=1):
    assert n
    g=gcd(a,b,c,d,n)*(1 if n>0 else -1)
    return a//g,b//g,c//g,d//g,n//g
def add(x,y):
    a,b,c,d,n=x
    e,f,g,h,m=y
    return elt(a*m+e*n,b*m+f*n,c*m+g*n,d*m+h*n,n*m)
def scale(x,s,k=1):
    a,b,c,d,n=x
    return elt(s*a,s*b,s*c,s*d,n*k)
def mul(x,y):
    a,b,c,d,n=x
    e,f,g,h,m=y
    return elt(a*e+2*b*f+5*c*g+10*d*h,a*f+b*e+5*(c*h+d*g),
               a*g+c*e+2*(b*h+d*f),a*h+d*e+b*g+c*f,n*m)
def inv(x):
    a,b,c,d,n=x
    # Multiply by the conjugate changing the sign of sqrt(2), then of sqrt(5).
    y=(a,-b,c,-d,n)
    p,zero,r,z,m=mul(x,y)
    assert zero==z==0
    w=mul(y,(p,0,-r,0,m))
    out=scale(w,m*m,p*p-5*r*r)
    assert mul(x,out)==elt(1)
    return out
def total(seq):
    t=Z
    for x in seq:t=add(t,x)
    return t
Q=10**180
roots=[isqrt(k*Q*Q) for k in [2,5,10]]
def interval(x):
    a,b,c,d,n=x
    lo=hi=a*Q
    for v,r in zip([b,c,d],roots):
        lo+=v*r+min(0,v)
        hi+=v*r+max(0,v)
    return lo//n,-((-hi)//n)
def norm(x):
    l,u=interval(x)
    return max(-l,u)
def solve(K,loads):
    m=[r.copy() for r in K]
    rhs=[r.copy() for r in loads]
    for i in range(48):
        assert interval(m[i][i])[0]>0
        v=inv(m[i][i])
        adj=[j for j in range(i+1,48) if m[i][j]!=Z]
        for j in adj:
            f=scale(mul(m[i][j],v),-1)
            for k in adj:
                if k>=j:m[j][k]=add(m[j][k],mul(f,m[i][k]))
            for b in rhs:b[j]=add(b[j],mul(f,b[i]))
        m[i][i]=v
    for b,F in zip(rhs,loads):
        for i in range(47,-1,-1):
            t=total(mul(b[j],m[i][j]) for j in range(i+1,48) if m[i][j]!=Z)
            b[i]=mul(m[i][i],add(b[i],scale(t,-1)))
        assert all(total(mul(x,y) for x,y in zip(row,b) if x!=Z)==f for row,f in zip(K,F))
    return rhs

# Geometric construction by pairwise distance, independent of the member ordering in Model.lean.
points=[(x,y,z) for z in range(5) for x,y in product([-1,1],repeat=2)]
def edges():
    for j,(x,y,z) in enumerate(points):
        if z==0:continue
        for i,(u,v,w) in enumerate(points[:j]):
            if z-w>1:continue
            r=(x-u,y-v,z-w)
            n=sum(t*t for t in r)
            if n not in [1,4,5,8]:continue
            row={3*(l-4)+k:s*t for l,s in [(j,1),(i,-1)] if l>=4 for k,t in enumerate(r) if t}
            yield z-1,n,row
bars=list(edges())
assert len(bars)==72
def run(stories):
    K=[[Z]*48 for _ in range(48)]
    for j,n,row in bars:
        a,b,c,d=stories[j]
        # Multiply K and F by 800000 to clear all rational denominators.
        wt={1:elt(800*a),5:elt(0,0,32*b),4:elt(100*c),8:elt(0,25*d)}[n]
        for i,u in row.items():
            for k,v in row.items():
                K[i][k]=add(K[i][k],scale(wt,u*v))
    f,g=[Z]*48,[Z]*48
    f[36:39]=[elt(800000),elt(800000),elt(-800000)]
    g[38::3]=[elt(-800000)]*4
    u,v=solve(K,[f,g])
    peak=scale(u[36],3,100)
    assert u[36]==u[37]
    low,high=interval(peak)
    assert low>max(norm(scale(x,3,100)) for x in u[:36]+u[38:]+v)
    for x in [u,v]:
        for _,n,row in bars:
            stress=scale(total(scale(x[i],t) for i,t in row.items()),5,n)
            assert norm(stress)<25*Q
    # Restore the counterclockwise corner convention for Lean's exact residual checks.
    for vec in [u,v]:
        den=lcm(*(x[4] for x in vec))
        ordered=[vec[12*i+3*j+k] for i in range(4) for j in [0,2,3,1] for k in range(3)]
        tokens=[den]+[c*(den//n) for *coeff,n in ordered for c in coeff]
        cert.append(" ".join(map(str,tokens)))
    return peak
order=['W1','W2','W3','R1','R2','R3','T']
lower=[2496429700745623,2496071233728186,2498166064577684,2496484529492110,
       2496026123600932,2497911860090122,2500093498682694]
out={}
cert=[]
for name,tick in zip(order,lower):
    a={'R':[1800,1266,563,196],'W':[1990,1228,563,196],'T':[1800,1266,602,196]}[name[0]]
    b=[563]*4
    b[1 if name=='T' else int(name[1])-1]=442
    c=[111]*3+[391 if name.startswith('W') else 442]
    d=[111]*3+[602 if name.startswith('R') else 563]
    val=run(list(zip(a,b,c,d)))
    lo,hi=interval(val)
    assert tick*Q < lo*10**16 <= hi*10**16 < (tick+1)*Q
    out[name]=list(val)
print(json.dumps(out,indent=2))
if len(argv)>1:
    with open(argv[1],"w",encoding="ascii",newline="\n") as stream:
        stream.write("\n".join(cert[:6])+"\n")
if len(argv)>2:
    with open(argv[2],"w",encoding="ascii",newline="\n") as stream:
        stream.write("\n".join(cert[6:])+"\n")
