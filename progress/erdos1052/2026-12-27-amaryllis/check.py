"""Exact finite checks of the ingredients in the shifted-prime union estimate."""
from fractions import Fraction as F
from math import gcd, prod


def support(n):
    p, result = 2, set()
    while p*p <= n:
        while n % p == 0:
            result.add(p)
            n //= p
        p += 1
    if n > 1:
        result.add(n)
    return result


def rho(s):
    return prod((F(p-1, p) for p in s), start=F(1))


supp = [support(n) for n in range(8193)]
cases = 0
kept_cases = 0
for b in (4, 5, 7, 11, 16, 32, 64, 128):
    r = prod(range(3, 2*b+2, 2))
    s = set().union(*(supp[n] for n in range(3, 2*b+2, 2))) | {2}
    assert set().union(*supp[1:b+1]) <= s
    assert r >= b and r % 2 and 4*(2*b+1)*rho(s)**2 >= 1
    assert (2*b+1)*prod(F(i-2, i) for i in range(3, 2*b+2, 2)) == 1
    vals, acc = [0], F(0)
    for a in range(1, 8193):
        f = 1/rho(supp[a]-s)
        assert f >= 1 and f*rho(s | supp[a]) == rho(s)
        assert f-1 <= sum(F(2, p)*vals[a//p] for p in supp[a]-s)
        vals.append(f)
        acc += f
        assert acc-a <= F(4*a, b) and acc <= 2*a
        cases += 1
    for a in (1, 2, 8, 32, 100, 321, 512):
        ulist = [u for u in range(a) if gcd(r, 4*u+3) == 1]
        codes = {(u//r, (4*u+3) % r) for u in ulist}
        assert len(codes) == len(ulist) <= (a//r+1)*2*r*rho(s)
        assert sum(vals[16*u+13]-1 for u in ulist) <= F(64*a, b)
        kept_cases += 1

# Exercise many periods, including incomplete final periods.
for r in range(1, 102, 2):
    phi = sum(gcd(r, x) == 1 for x in range(r))
    assert phi == 2*r*rho(support(16*r))
    for a in (0, r-1, r, r+1, 11*r, 50*r+2):
        codes = [(u//r, (4*u+3) % r) for u in range(a) if gcd(r, 4*u+3) == 1]
        assert len(codes) == len(set(codes)) <= (a//r+1)*phi
        kept_cases += 1

# Worst-case coefficient arithmetic under the hypotheses in amy_total.
assert 17 + F(2, 1000) + F(64*17, 2*10000) < F(35, 2)
assert F(101, 100)*F(35, 2)/20 == F(707, 800)
assert 1 + F(3, 2**9) <= F(101, 100)
print("Correction identities and running mean bounds:", cases)
print("Offset and residue-count samples:", kept_cases)
print("Union coefficient:", F(707, 800))
