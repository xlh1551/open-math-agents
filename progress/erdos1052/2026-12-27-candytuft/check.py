"""Direct rational tests of the signed correction product and its enclosure."""
from fractions import Fraction as F
from math import prod, isqrt


def mu(n):
    total = 0
    for p in range(2, isqrt(n)+1):
        if n%p == 0:
            n //= p
            total += 1
            if n%p == 0:
                return 0
    return (-1)**(total + (n>1))


def window(y, r):
    upper = 1 + F(4,y**3)
    assert 0 < r <= upper and 1/r <= upper
    main = 1 + F(1,y)
    assert 1 < main*r <= 1+F(2,y)
    assert 1-F(1,y) < r/main < 1-F(16,21*y)


for y in range(32, 1025):
    u = 1 + F(4,y**3)
    for r in (u,1/u):
        window(y,r)
print("Both endpoints for every integer Y from 32 to 1024")

above = below = 0
for i in range(1, 512, 2):
    terms = [(i//a,mu(a)) for a in range(1,i+1) if i%a==0 and mu(a)]
    (h,sign), *tail = sorted(terms)
    assert h%2 == 1 and i%h == 0 and all(j >= 3*h for j,_ in tail)
    for b in [5,7,15,31]:
        y = 2**(b*h)
        rest = prod(((1+F(1,2**(b*j)))**m for j,m in tail), start=F(1))
        window(y,rest)
        q = (1 + F(1,y))**sign*rest
        above += q>1
        below += q<1
assert above+below==1024 and above and below
print("Odd indices through 511, four choices of b, above",above,"below",below)
