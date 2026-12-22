"""Exact small tests for the paper argument in DENSITY.md. Not part of the Lean proofs."""
from fractions import Fraction as Q
from math import gcd, lcm, prod
if not __debug__:
    raise SystemExit("Enable assertions")

def harmonic(n, r=1):
    return sum(Q(1,a) for a in range(1,n+1) if gcd(a,r)==1)

def sigma(r):
    return sum(Q(1,a) for a in range(1,r+1) if r%a==0)

def factors(n):
    return [p for p in range(2,n+1)
            if n%p==0 and all(p%i for i in range(2,p))]

periods=intervals=0
for g in (3,5,7,9,11,13,19,29,39,53,81):
    R=6*abs(g-4)
    for X in (3,5,7,8):
        D=X*X
        B={b:factors(b) for b in range(1,D+1) if gcd(b,R)==1}
        B={b:primes for b,primes in B.items() if prod(primes)==b}
        primes=[b for b,v in B.items() if len(v)==1]
        H=sum(Q(2**len(v),b) for b,v in B.items())
        A=harmonic(X,R)
        assert H>=A*A/4 and harmonic(X)<=2*sigma(R)*A

        def marked(p,x):
            return x%p==0 or (4*x+g-4)%p==0

        def scaled(b,x):
            return prod(2-p*marked(p,x) for p in B[b])

        # Evaluate b*c*F_b*F_c over the full lcm period with integer sums.
        table={b:[scaled(b,x) for x in range(b)] for b in B}
        for b in B:
            for c in B:
                L=lcm(b,c)
                tot=sum(table[b][x%b]*table[c][x%c] for x in range(L))
                assert tot==(L*prod(2*(p-2) for p in B[b]) if b==c else 0)
                periods+=1
        for N in (D-1,2*D+1,197):
            count=0
            moment=0
            for x in range(1,N+1):
                T=sum(Q(table[b][x%b],b) for b in B)
                if not any(marked(p,x) for p in primes):
                    assert T==H
                    count+=1
                moment+=T*T
            assert count*H*H<=moment<=N*H+D**4
            intervals+=1
total=0
for Y in range(1,1025):
    total+=sigma(Y)**2
    assert total<=8*Y

assert 121*12289==1486969<1500000
print("Density note tests on periods, intervals and divisor-sum cutoffs",periods,intervals,Y)
