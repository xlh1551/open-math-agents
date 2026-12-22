"""Negative offset residue and estimate checks, with no perfect-number assumption."""
from collections import Counter
from math import isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def row(A, p):
    # Sign and modulus factor agree with Impatiens.
    if A % 2:
        return 1, 3, 8, 13
    return {1: (1, 15, 12, 18), 3: (-1, 3, 4, 12),
            5: (-1, 5, 5, 14), 7: (1, 1, 5, 10)}[p % 8]


def residues():
    counts = Counter()
    gaps = Counter()
    examples = 0
    for p in range(17, 4097, 2):
        if not prime(p):
            continue
        for A in range(1, 5):
            for k in range(1, 25):
                r = A*(p-1)+1-2*k
                e = p*r
                if r > 4*p or e < 524599:
                    continue
                sign, c, _, _ = row(A, p)
                counts[A % 2, c] += 1
                R = pow(2, e//2, c*p)
                assert e//2+k == p//2*(r+A)
                assert (R*2**k-sign) % (c*p) == 0
                assert e < 4*p*p
                L = c*p
                s = e.bit_length()-1
                b = (c*c).bit_length()-1
                X = 4**k
                assert p >= 363
                if sign < 0:
                    assert c >= 3 and 4*35**2 * 2**b <= (66*c)**2
                for t in (0, 1, 2, k, k+3, k+8):
                    u = 2*t+1
                    B = 2**u
                    W = 2**(t+k)
                    Q = X+2*(W-sign)**2
                    assert Q % 4 == 2 and X*B == 2*W**2
                    # Choose a small odd quotient in the required residue class.
                    q = (1+2*(2**t-R)**2) % L
                    if q < 2:
                        q += L
                    if q % 2 == 0:
                        q += L
                    assert (X*q-Q) % (2*L) == 0 and X*q != Q
                    if X*q > Q:
                        assert X*q > 2*L
                        gaps["above"] += 1
                    elif sign > 0:
                        assert X*B > 2*L
                        gaps["below positive"] += 1
                    else:
                        assert W >= 33 and 66*L <= 35*B*X
                        gaps["below negative"] += 1
                    m = q.bit_length()
                    assert max(2*u, 2*m)+4*k >= s+1+b
                if A == 2 and k == 2:
                    assert e == p*(2*p-5)
                    for u in (1, 3):
                        assert 2*u+8 <= s+b and u+8 <= 12+b
                    for u in range(1, 17, 2):
                        assert u < 17+b
                    examples += 1
    assert len(counts) == 5 and len(gaps) == 3
    print("Factorizations and special cases", sum(counts.values()), examples)
    print("Synthetic quotients", sum(gaps.values()), dict(gaps))


if __name__ == "__main__":
    residues()
