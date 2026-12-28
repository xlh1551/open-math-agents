"""Check the exponent bound, Fermat filter, group example and full-key substitution."""
from collections import Counter
from math import isqrt
from pathlib import Path
from hashlib import sha256
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
source = here.parent / "2026-12-28-paeonia53"
if not source.is_dir():
    source = here.parent / "paeonia53"
src = source / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "ba06ce45eb2651477b1ecd0966604447154084e3d2402e4265b17369fa890b94"
prev = run_path(str(src))

def modular(p):
    r=1
    f=p.bit_length()
    assert p-1<1<<f
    for i in reversed(range(f)):
        r=r*r*(1+(((p-1)>>i)&1))%p
    return r

def main():
    stats=Counter()
    for p in range(374,58000):
        a=modular(p)
        assert a==pow(2,p-1,p)
        prime=all(p%i for i in range(2,isqrt(p)+1))
        if prime:
            assert a==1
            stats['prime']+=1
        elif a==1:
            stats['pseudoprime']+=1
    assert all(modular(p)==1 for p in (2047,22153,2**31-1,2**61-1))
    assert all(modular(p)!=1 for p in (9,15,2**31,2**45))
    assert 2047==23*89
    print('Through 57999 starting at 374, primes retained',stats['prime'],'composites retained',stats['pseudoprime'])
    low,h,_=prev['cases'][6]
    assert low and h==(1,2,6,2,1)
    ore=prev['prev']
    assert len(list(ore['reduced'](7)))==6
    assert all(ore['tier'](u,v,j,L)!='open' for L,j,u,v,F in ore['reduced'](7))
    print('Group 7 selections rejected by short tests',6)
    # Enumerate costs and states for a branch that reaches a second scan.
    def run(k,cache):
        f,L,j,u,v,J=k
        if f and k in cache:
            return True
        if ore['tier'](u,v,j,L)!='open':
            return True
        lo,top,c=next(ore['windows'](L,j,u,v))
        if lo>=top or not c:
            return True
        if not f:
            return False
        F=frozenset(J)
        for x,i in prev['products'](lo,top,c,F)[1]:
            if x%6!=2 or any((x-1)%t==0 for t in range(2,101)) or modular(x-1)!=1:
                continue
            m,b,a,d,T=ore['child'](u,v,j,F,x-1,i)
            child=(f-1,m,b,a,d,tuple(sorted(T,reverse=True)))
            if not run(child,cache):
                return False
            if not cache:
                keys.add(child)
        return True
    keys=set()
    roots=[(6,L,j,u,v,tuple(sorted(F,reverse=True))) for L,j,u,v,F in ore['reduced'](12)]
    assert all(run(k,set()) for k in roots)
    assert keys and all(run(k,set()) for k in tuple(keys))
    assert all(run(k,keys) for k in roots)
    assert not any((k[0]-1,*k[1:]) in keys for k in keys)
    print('High group 12 roots',len(roots),'distinct full child keys rechecked',len(keys))

if __name__=='__main__':
    main()
