"""Exact finite checks independent of the Lean proofs. No candidate witnesses required."""
from fractions import Fraction
from math import gcd, lcm, prod

def divisors(n):
    return [m for m in range(1, n+1) if n%m == 0]

def sigma(n):
    return sum(Fraction(1,m) for m in divisors(n))

def primes(n):
    return [m for m in range(2,n+1) if len(divisors(m)) == 2]

def correlations():
    count = 0
    trials = 0
    X = 35
    ps = primes(X)
    for D in (1,2,5,6,18,77):
        B = {b:[p for p in ps if b%p==0] for b in range(1,X+1)
             if gcd(b,6*D)==1 and all(b%(p*p) for p in ps)}
        H = sum(Fraction(1,b) for b in B)
        assert sigma(6*D) >= 2 and X.bit_length()-1 <= 4*sigma(6*D)*H
        assert all(prod(B[b])==b for b in B)
        for E in (0,1,77,2**113+1):
            # Integer table for b times the local product.
            F = {b:[prod(1-p*((E+D*i)%p==0) for p in B[b]) for i in range(b)] for b in B}
            for b in B:
                for c in B:
                    L = lcm(b,c)
                    vals = [F[b][i%b]*F[c][i%c] for i in range(1,L+1)]
                    assert max(map(abs,vals)) <= b*c
                    assert sum(vals)==(0 if b!=c else b*prod(p-1 for p in B[b]))
                    count += 1
            for N in (1,17,129,4096):
                survivors = [i for i in range(1,N+1) if all((E+D*i)%p for p in ps)]
                assert all(F[b][i%b]==1 for i in survivors for b in B)
                assert len(survivors)*H**2 <= N*H+X**4
                trials += 1
    return count, trials

def ranges():
    assert sigma(6)==2 and sigma(36)==Fraction(91,36)
    assert (1+Fraction(1365,64)*2) <= 22*2
    assert 22*sigma(36) <= 56
    for t in range(80,5001):
        r=t//5
        X=2**r
        assert 225*(r+1)**2<=X and 4*t<=21*r
        assert 9*t*t*X**4<=2**t and 64*X**4<=2**t
        for N in (2**t,2**(t+1)-1):
            L=(N+5)//6
            if t>=83:
                assert L>=2**80 and t <= L.bit_length()+2 and 59*L <= 10*N
            else:
                assert t*L<=14*N
    for E in range(24):
        for N in range(257):
            F = E+(7-E%6)%6
            assert all(F+6*((e-E)//6)==e and (e-E)//6<(N+5)//6
                       for e in range(E,E+N) if e%6==1)
    return 4921,24*257

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Pair correlations and finite sieves", correlations())
    print("Log scales and translated intervals", ranges())
