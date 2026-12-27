"""Check the Oncidium counting and rounding estimates with integer arithmetic.

The modular examples are synthetic and make no claim about instances of Data.
"""
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def codes():
    total = pairs = 0
    for T in range(15, 101):
        U = 1 + (61*T) % 150
        L = (T+U-12)//2
        decoder = {}
        for s in range(15, T+1):
            for m in range(2, (s+U-12)//2 + 1):
                l = m+(T-s)//2
                parity = (T-s) % 2
                assert m <= l <= L
                assert T + 2*m - 2*l - parity == s
                for b in (0, 1):
                    key = (parity, b, l, m)
                    assert key not in decoder
                    decoder[key] = s
                    total += 1
        # Use the exact row budget, with integer rounding down.
        inner = outer = 0
        for m in range(L+1):
            row = (2**23*40**m)//33**m
            inner += row
            outer += inner
            assert 33**m * outer <= 2**29 * 40**m
        used = sum((2**23*40**m)//33**m for _, _, _, m in decoder)
        assert used <= 4*outer
        assert used**36 <= 2**(1056+5*(U+T))
        pairs += 1
    print('distinct code headers, rectangular budgets', total, pairs)


def prime(p):
    return p > 1 and all(p % a for a in range(2, isqrt(p)+1))


def myrtle():
    total = forced = 0
    for p in range(2001, 9000, 2):
        if not prime(p):
            continue
        for delta in (6, 12, 18, 24, 30):
            r = p+delta
            if not prime(r):
                continue
            e, T = p*r, 2**delta
            assert e % 6 == 1
            assert pow(2, e//2, p) == pow(2, delta//2, p)
            assert pow(2, e//2+delta//2, r) == 1
            for u in range(1, 42, 2):
                U = max(delta, u)
                B, X = 2**u, 2**((delta+u+3)//2)
                for C in (1, B):
                    q = (1+B+C*pow(2, e, e)-pow(2, e//2+(u+3)//2, e)) % e or e
                    assert (q+X-1-B-2*C*T) % p == 0
                    assert (T*q+X-T*(1+B)-2*C) % r == 0
                    total += 1
                    if T*T <= 2*p and B*T <= 2*p:
                        assert 16*q*q >= B*e
                        forced += 1
                    elif 16*q*q < B*e:
                        assert e.bit_length()-1 <= 4*U
    print('synthetic two-factor congruences, excluded by size', total, forced)


def rounded_estimates():
    tests = 0
    for N in [1, 2, 3] + [2**j+k for j in range(2, 81) for k in (-1, 0, 1)]:
        T = N.bit_length()-1
        for U in range(0, 96):
            if T+U < 12:
                continue
            L = (T+U-12)//2
            ceiling = (2**31 * 40**L)//33**L
            assert ceiling**36 <= 2**(1056+5*U)*N**5
            tests += 1
    print('rounded power checks', tests)
    for U in range(4, 5001):
        assert 31+(5*((5*U-12)//2)+17)//18 <= 30+(25*U+35)//36
        assert 31+(5*((3*U-12)//2)+17)//18 <= 30+(5*U+11)//12
    print('both distinct-prime bounds checked through U=5000')


def headlines():
    assert 40**18 <= 33**18 * 2**5
    assert 2**30 + 2**22 + 2**13 <= 2**31
    for R in range(4, 5001):
        for U, T, f in ((R, 23*R//5, (7*R+8)//9),
                        (7*R//5, 141*R//25, (44*R+44)//45)):
            L = (T+U-12)//2
            assert T >= 4*U
            assert (5*L+17)//18 + 1 <= f
            assert 31+(5*L+17)//18 <= 30+f
            b = (2*R//9 if U == R else R//45)-32
            if b >= 0:
                assert b+31+f <= R-1
            if R == 256 and U == R:
                assert T+1 == 1178 and 31+f == 231 and b == 24
            if R in (128, 256, 1024):
                print('R, U, T, actual exponent, joint residue exponent', R,U,T,31+(5*L+17)//18,31+f)
    print('both headline inequalities checked through R=5000')


if __name__ == '__main__':
    codes()
    myrtle()
    rounded_estimates()
    headlines()
