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
    gaps = [0, 0]
    for p in range(17, 4097, 2):
        if not prime(p):
            continue
        for A in range(1, 5):
            for k in range(1, 25):
                r = A*(p-1)+1-2*k
                e = p*r
                if r > 4*p or e < 65536:
                    continue
                sign, c, low, high = row(A, p)
                counts[A % 2, c] += 1
                R = pow(2, e//2, c*p)
                assert e//2+k == p//2*(r+A)
                assert (R*2**k-sign) % (c*p) == 0
                assert e < 4*p*p
                L = c*p
                for t in (1, k, k+1, k+2, k+7):
                    u = 2*t-1
                    B = 2**u
                    q0 = B+9
                    qmod = B+(1-(R << t))**2
                    if k < t:
                        Q = B+((1 << (t-k))-sign)**2
                        assert (Q-qmod) % L == 0 and (Q-q0) % 8 == 0
                        assert 0 < Q <= 2*B+1 < 2*q0
                        gaps[0] += 1
                    else:
                        a = k-t
                        Q = 4**a*B+((1 << a)-sign)**2
                        assert (Q-4**a*qmod) % L == 0
                        assert 0 < Q < 4**a*q0
                        gaps[1] += 1
    assert len(counts) == 5
    print("By parity and modulus factor", sorted(counts.items()))
    print("Factorizations", sum(counts.values()))
    print("Direct and scaled comparisons", gaps)


if __name__ == "__main__":
    residues()
