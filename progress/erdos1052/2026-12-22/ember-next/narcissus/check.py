"""Independent integer checks of the residue choice and height inequalities."""
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))

primes = [p for p in range(2, 60001) if prime(p)]

def primorial(n):
    assert n <= 60000
    return prod(p for p in primes if p <= n)

def phase(r):
    return (9 + 2*r*(2*r+1)) % 16

assert sorted(phase(r) for r in range(8)) == list(range(1,16,2))
for N in range(3, 1025):
    P = primorial(N)
    M = P//2
    assert P%4 == 2 and (M*M)%8 == 1
    for r in range(8):
        u = (8+r*M)*P
        assert u >= 8*N and u%P == 0 and u%16 == 2*r
        y = (u*(u+1)+3)//4
        assert y == (u*(u+1)+2)//4 and y >= u
        assert (9+u*(u+1))%16 == phase(r)
print(1022*8, "offset checks")

def check(N,u,r):
    assert u >= 8*N and u % primorial(N) == 0 and u%16 == 2*r
    y = (u*(u+1)+3)//4
    P = primorial(y)
    X = 4*P+u
    e = X*X+X+1
    A = P*(4*P+2*u+1)
    assert A%P == 0 and A%4 == 2 and A >= 12*y+60
    assert e == 4*A+u*(u+1)+1 and abs(e-4*A-4*y) == 1
    assert e%16 == phase(r) and gcd(e,primorial(N)) == 1
    assert 3*e+40 <= 13*A
    assert e < 32*P*P <= 2**(4*y+5)
    assert 4*(A-1)+(e.bit_length()-1) <= e+1
    for p in primes[:300]:
        if e%p == 0:
            assert p>N and p%6 == 1
    return e.bit_length()

lengths = []
for N in range(3,7):
    for r in range(8):
        # Use short representatives to evaluate the full second primorial.
        u = next(u for u in range(8*N,481) if u%primorial(N) == 0 and u%16 == 2*r)
        lengths.append(check(N,u,r))
for r in range(8):
    lengths.append(check(3,(8+3*r)*6,r))
print(len(lengths), "full evaluations, maximum bits", max(lengths))
