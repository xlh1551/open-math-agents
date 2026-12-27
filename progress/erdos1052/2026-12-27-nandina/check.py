"""Check the counting estimates, sign identities and odd residue sets.

The arithmetic inputs are synthetic and do not assert any instances of Data.
"""
from math import gcd
from random import Random

if not __debug__:
    raise SystemExit('Enable Python assertions to run this check.')


def prime_factors(n):
    factors = set()
    d = 2
    while d*d <= n:
        if n%d == 0:
            factors.add(d)
            while n%d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        factors.add(n)
    return factors


def t(n):
    return (5*n+17)//18


def absolute():
    cases = factors = worst = recovered = 0
    for u in range(9, 24, 2):
        M = 1 << u
        V = 1 << ((u+3)//2)
        b = 1 << ((u+4)//4)
        digits = 1 << (u-8)
        seen = set()
        for q in range(1, digits, 2):
            D = pow(q, -1, digits)
            assert D not in seen and D*q % digits == 1
            seen.add(D)
            for sign in [-1, 1]:
                X = M+3+sign*V-q
                assert 0 < X < 2*M
                big = {p for p in prime_factors(X) if p >= b}
                assert len(big) <= 3
                worst = max(worst, len(big))
                cases += 1
                factors += len(big)
                for e in big:
                    s = e.bit_length()-1
                    k = X//e
                    assert k > 0 and e*k + q == M+3+sign*V
                    if u >= s+3 and q < 1 << ((u+s-12)//2):
                        assert 16*k <= 17*(1 << (u-s))
                        recovered += 1
    print('odd-quotient/sign cases, large prime factors, max per case, size-filtered',
          cases, factors, worst, recovered)


def collapsed():
    rng = Random(20261227)
    cases = 0
    for R in range(1, 181):
        B = 1 << R
        for u in (2*R+1, 2*R+3, 10*R+7, 3333):
            M = 1 << u
            V = 1 << ((u+3)//2)
            for _ in range(5):
                d = rng.getrandbits(R+50) | 1
                D = (d-1) % B + 1
                e = rng.getrandbits(R+50) | 1
                q = pow(d, -1, B)
                for sign in [-1, 1]:
                    k = ((M+3+sign*V-q)*pow(e, -1, B)) % B
                    assert (q+e*k-(M+3+sign*V)) % B == 0
                    assert (1+D*((e%B)*k)-3*D) % B == 0
                    cases += 1
    print('collapsed synthetic congruences', cases)


def fibers():
    # Compare direct congruence tests with solving for each multiplier's residue.
    samples = worst = 0
    for R in range(1, 9):
        B = 1 << R
        for D in range(1, B, 2):
            rhs = (3 * D - 1) % B
            for K in range(R):
                direct = {r for r in range(1, B, 2)
                          if any(D*r*k % B == rhs for k in range(1, 1 << (K+1)))}
                by_k = set()
                for k in range(1, 1 << (K+1)):
                    g = gcd(k, B)
                    if rhs % g:
                        continue
                    first = (rhs//g * pow(D*(k//g), -1, B//g)) % (B//g)
                    if first % 2:
                        by_k.update(range(first, B, B//g))
                assert by_k == direct and len(direct) <= 1 << K
                samples += 1
                worst = max(worst, len(direct))
    print('small affine fibers, largest size', samples, worst)


def bounds():
    A, C, Q = 10_000_000, 3_200_000, 776057
    assert 33**2*(A+6*Q) <= 40**2*A
    assert A*33**6 <= C*40**6
    assert C+Q+1 < 2**22
    prefix = 0
    for U in range(8, 5301):
        if U%2:
            a = U-8
            prefix += 6*((Q*40**a)//33**a)
        k = (U-7)//2
        assert 2*k+1+6 <= U and 2*k+9 > U
        b = (U+4)//4
        assert U < 4*b and b <= t(U)
        assert 33**(2*k+1)*prefix <= A*40**(2*k+1)
        assert prefix <= C*(1 << t(U))
    for R in range(4, 1501):
        for U, K, headline in ((14*R//5, R//2, (7*R+8)//9),
                               (88*R//25, 7*R//10, (44*R+44)//45)):
            assert U >= 2*R and K+1 <= R
            assert max(t(U), t(R)+K) <= headline
            assert (C+1)*(1 << t(U))+Q*(1 << (t(R)+K)) <= 1 << (22+headline)
            b = R//45-23 if U == 88*R//25 else 2*R//9-23
            if b >= 0:
                assert b+22+headline <= R-1
            if R in (128, 256, 512, 1024):
                print('R, U, K, headline exponent', R, U, K, 22+headline)
    print('absolute and relative bounds checked through U=5300 and R=1500')


if __name__ == '__main__':
    absolute()
    collapsed()
    fibers()
    bounds()
