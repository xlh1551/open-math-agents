"""Checks of the complete-period and interval identities used in Zephyr."""
from fractions import Fraction as Q
from math import gcd, lcm, prod

if not __debug__:
    raise SystemExit("Enable assertions")

def prime(n):
    return n>=2 and all(n%d for d in range(2,n))

def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and prime(p)]

def permitted(D,g):
    return [p for p in range(5,D+1) if prime(p) and g%p!=4]

def divisors(D,g):
    return {b:factors(b) for b in range(1,D+1)
            if gcd(b,6*abs(g-4))==1 and prod(factors(b))==b}

def sieve(N,D,g):
    # Index x represents height x+1. Mark each of the two progressions.
    keep=bytearray([1])*N
    for p in permitted(D,g):
        a=(4-g)*pow(4,-1,p)%p
        assert a!=0
        for start in (p-1,a-1):
            keep[start::p]=bytes(len(range(start,N,p)))
    return sum(keep)

def scaled(b,x):
    return prod(2-p*((x%p==0) + ((4*x+g)%p==4)) for p in B[b])

periods=intervals=large=0
for g in [0,1,2,3,4,5,7,9,11,25,29,39,53,81,119]:
    for D in [1,4,5,7,11,23,35,55]:
        B=divisors(D,g)
        assert 1 in B
        assert [p for p in B if prime(p)]==permitted(D,g)
        H=sum(Q(2**len(v),b) for b,v in B.items())
        table={b:[scaled(b,x) for x in range(b)] for b in B}
        for b in B:
            for c in B:
                L=lcm(b,c)
                tot=sum(table[b][x%b]*table[c][x%c] for x in range(L))
                diag=prod(2*(p-2) for p in B[b])
                assert tot==(L*diag if b==c else 0)
                periods+=1
        for N in (0,1,D,2*D+1,301):
            moment=ct=0
            for x in range(1,N+1):
                T=sum(Q(table[b][x%b],b) for b in B)
                if all(x%p and (4*x+g-4)%p for p in permitted(D,g)):
                    assert T==H
                    ct+=1
                moment+=T*T
            assert sieve(N,D,g)==ct
            assert ct*H*H<=moment<=N*H+D**4
            intervals+=1
        for N in (D**4,D**4+17):
            assert sieve(N,D,g)*H<=2*N
            large+=1
print("Exact complete periods, small intervals, D^4 boundary checks",periods,intervals,large)

# Test the translation x=h-1 and both linear forms for small intervals.
# These pairs only model the arithmetic hypotheses, without forest assumptions.
tested=0
for g in range(3,44,2):
    for D in (5,7,11,13):
        N=4000
        small=[p for p in range(2,D+1) if prime(p)]
        eligible=set()
        for h in range(D+1,N+1):
            e=4*h+g-4
            if e>N:
                break
            if not prime(h) or any(e%p==0 for p in small):
                continue
            x=h-1
            assert 0<=x<N and 4*(x+1)+g-4==e
            assert all((x+1)%p and (4*(x+1)+g)%p!=4 for p in permitted(D,g))
            eligible.add(e)
        assert len(eligible)<=sieve(N,D,g)
        tested+=len(eligible)
print("Pairs in the arithmetic transfer test",tested)
