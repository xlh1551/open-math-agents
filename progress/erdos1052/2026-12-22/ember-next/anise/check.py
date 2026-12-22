"""Exact arithmetic cross-checks of Anise. Run with Python 3."""
from fractions import Fraction as Q
from math import gcd, comb, isqrt
from functools import cache

if not __debug__:
    raise SystemExit("Run with assertions enabled")


@cache
def divs(n):
    a = [i for i in range(1, isqrt(n)+1) if n % i == 0]
    return a + [n//i for i in a if i*i != n]


@cache
def free(n):
    return all(n % (i*i) for i in range(2,isqrt(n)+1))


@cache
def sigma(n):
    return sum(Q(1,i) for i in divs(n))


cases = 0
pairs = 0
for r in range(0,8):
    X = 2**r
    T = sum(Q(1,i*i) for i in range(1,X+1))
    L = sum(Q(1,i) for i in range(1,X+1))
    assert L >= Q(r,2) and T <= 2
    for R in [1,2,3,4,5,6,12,30,42,66,90,102,210,2310]:
        C = [i for i in range(1,X+1) if free(i) and gcd(i,R) == 1]
        A = sum(Q(1,i) for i in C)
        H = sum(Q(len(divs(i)),i) for i in range(1,X*X+1) if free(i) and gcd(i,R) == 1)
        assert L <= T*sigma(R)*A and A*A <= T*H
        assert r*r <= 32*sigma(R)**2*H
        for a in C:
            for b in C:
                k = gcd(a,b)
                x,d = a//k, a*b//(k*k)
                assert free(d) and gcd(d,R) == 1 and d <= X*X and x in divs(d)
                assert (k*x,k*(d//x)) == (a,b)
                pairs += 1
        cases += 1
print("Harmonic comparisons and decoded ordered pairs",cases,pairs)

S = G = L = U = 0
for Y in range(1,2049):
    L += Q(1,Y)
    U += L/(Y*Y)
    S += sigma(Y)**2
    if Y >= 3 and Y%2:
        G += sigma(6*abs(Y-4))**2
    assert U <= 4 and S <= 2*Y*U <= 8*Y and G <= 96*Y
print("Divisor and gap averages",Y)

for t in range(288,4097):
    r = t//9
    D = 2**(2*r)
    M = 128*D**4*t
    g = t//2
    assert 256 <= D and D**4 <= 2**t and r*r*M <= 2**t
    assert t <= 10*r and 4*D+g <= 256*D**4*g <= M
print("Binary cutoff checks",t-287)

pi = 0
for N in range(1,1025):
    if len(divs(N)) == 2:
        pi += 1
    t = N.bit_length()-1
    assert comb(N,N//2) <= N**pi
    assert 2**N <= (N+1)*N**pi and N <= (t+1)*(pi+1)
    if t >= 2:
        assert N <= 3*t*pi
print("Central binomial and prime comparisons",N)
