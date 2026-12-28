"""Check least-prime bounds by exact rational comparisons and test endpoint rounding."""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
from hashlib import sha256
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
source = here.parent / "2026-12-28-oleander53"
if not source.is_dir():
    source = here.parent / "oleander53"
src = source / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "22dde2a681f7a243f23b0cb9df0070b317b3b19ee90f9a70eaa3f41b1e08cdaa"
prev = run_path(str(src))

D, levels = prev['D'], prev['levels']
L0, tier, terminals, rows = (prev[k] for k in ('L','tier','terminals','rows'))

def windows(L,j,u,v):
    assert 0 < v < u
    for k,H in levels:
        if j<=k:
            continue
        exponent = min(120,max(0,H-max(1,(u-1).bit_length()))//(j-k))
        R = 1<<exponent
        if R<max(L,j) or u*R**(j-k)>1<<H:
            continue
        price = Q(v,u)*Q(D+1,D)
        if R*price>=R-j:
            continue
        c = j-k-1
        lo = max(L, v//(u-v)+1)
        y = u*D*(R-k-1)
        gap = y-v*(D+1)*R
        assert gap>0
        top = min(R,c*y//gap)
        for p in (lo-1,lo,top-1,top):
            assert (lo<=p)==(p>=L and Q(v,u)<p*(1-Q(v,u)))
            assert (p<top)==(p<R and (p+1)*(R-k-1-price*R)<=c*(R-k-1))
        yield lo,top,c

def child(u,v,j,F,p,i):
    x,y = u*p, v*(p+1)
    g = gcd(x,y)
    assert x>y and 0<i<=j
    assert Q(y//g,x//g)==Q(v,u)*Q(p+1,p)
    return p+1,j-i,x//g,y//g,frozenset({p}|{q for q in F if (p+1)%q})

def reduced(group):
    _,leaves = terminals(group)
    for u,v,j,F in leaves:
        q = Q(v,u)
        yield L0,j,q.denominator,q.numerator,F

def main():
    n = 0
    for x in (1,2,10,11,22000,58000,2**80):
        for a in (2,3,11,2**93):
            for b in (a*x-1,a*x,a*x+1):
                for p in (x-1,x,x+1):
                    assert (b//a+1<=p)==(Q(b,a)<p)
                    assert (p+1<=b//a)==(p+1<=Q(b,a))
                    n+=1
    print('Rounding tests for each endpoint',n)
    count = total = empty = 0
    for L,j,u,v,F in reduced(21):
        if tier(u,v,j,L)!='open':
            continue
        count+=1
        choices = list(windows(L,j,u,v))
        assert choices
        total+=len(choices)
        empty+=any(top<=lo or not c for lo,top,c in choices)
    assert (count,empty)==(16,10)
    print('Group 21 after short tests',count,'valid windows',total,'states with an empty window',empty)

if __name__=='__main__':
    main()
