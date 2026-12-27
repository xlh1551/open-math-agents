"""Check the identities on small odd exponents using exact rational arithmetic."""
from fractions import Fraction
from math import gcd, prod


def divisors(n):
    return [j for j in range(1, n+1) if n % j == 0]


def squarefree_primes(n):
    factors = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            factors.append(d)
            n //= d
            if n % d == 0:
                return None
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append(n)
    return factors


def mobius(n):
    factors = squarefree_primes(n)
    return 0 if factors is None else (-1)**len(factors)


def phi(n):
    return sum(gcd(j,n)==1 for j in range(1,n+1))


def corr(b, j):
    return 1 + Fraction(1, 2**(b*j))


cases = splits = identities = 0
for e in range(1, 56, 2):
    factors = squarefree_primes(2**e+1)
    if factors is None:
        continue
    cases += 1
    for b in divisors(e):
        E = e//b
        blocks = {i:1 for i in divisors(E)}
        for r in factors:
            order = next(j for j in range(1,E+1) if pow(-2,b*j,r)==1)
            blocks[order] *= r
        assert blocks[1] == 2**b+1
        assert (blocks[1]//3)*prod(v for i,v in blocks.items() if i>1)==(2**e+1)//3
        splits += 1
        for i, block in blocks.items():
            ds = divisors(i)
            assert prod(blocks[j] for j in ds) == 2**(b*i)+1
            assert prod(Fraction(blocks[j],2**(b*phi(j))) for j in ds) == corr(b,i)
            assert prod(corr(b,j)**mobius(i//j) for j in ds) == Fraction(block,2**(b*phi(i)))
            identities += 1
        if e == 35 and b == 1:
            print("e = 35, b = 1, blocks",blocks)
assert cases > 10 and identities > splits > cases
print("Squarefree cases", cases, "splits", splits, "inversions", identities)
