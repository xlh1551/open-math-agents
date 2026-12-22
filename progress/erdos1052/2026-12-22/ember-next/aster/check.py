"""Recheck periodic sums, the two residue classes and the length arithmetic."""
from fractions import Fraction
from math import gcd, lcm, prod

def sigma(n):
    return sum(Fraction(1,b) for b in range(1,n+1) if n%b==0)

def check_periods():
    X = 55
    primes = [p for p in range(5,X+1) if all(p%q for q in range(2,p))]
    total = 0
    for g in (3,5,7,9,11,15,49):
        B = {b:[p for p in primes if b%p==0] for b in range(1,X+1)
             if gcd(b,6*abs(g-4))==1 and all(b%(p*p) for p in primes)}
        for u in (0, 1, 13, 2**101+5):
            def row(b,i):
                h = 12*(i+1)+u
                return prod(2-p*((h%p==0)+((4*h+g)%p==4)) for p in B[b])
            F = {b:[row(b,i) for i in range(b)] for b in B}
            for b in B:
                for c in B:
                    L = lcm(b,c)
                    val = sum(F[b][i%b]*F[c][i%c] for i in range(L))
                    assert gcd(L,12)==1
                    assert val==(b*prod(2*p-4 for p in B[b]) if b==c else 0)
                    total += 1
    return total

def check_sizes():
    for t in range(252,4097):
        r = t//9
        X = 1 << (2*r)
        M = 9*X**4*t
        assert 9*(9*r+8)**3 <= 2**r
        assert t*t <= 90*r*r and t*t*M <= 2**t
        assert 8*r >= t//2+12
        for N in (2**t,2**(t+1)-1):
            assert 45*(N//48+1+X**4) <= N
    assert 32*90 == 64*45 and 64*96+1==6145
    for N in range(64,8192):
        assert 252**2*((N+5)//6) <= 6145*N*3
    return 4096-252+1

def check_gaps():
    mass = 0
    total = 0
    for g in range(3,512,2):
        mass += sigma(6*abs(g-4))**2
        assert mass <= 96*g
        for E in (0,1,47,1001,2**104+37):
            es = [e for e in range(E,E+1000) if e%6==1 and e%16==g%16]
            f = es[0]
            for e in es:
                i = (e-f)//48
                assert e==f+48*i and i<1000//48+1
                assert (e+4-g)//4 == (f+4-g)//4 + 12*i
                total += 1
    return total

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(check_periods(),"periods,",check_sizes(),"scales,",check_gaps(),"gap positions")
