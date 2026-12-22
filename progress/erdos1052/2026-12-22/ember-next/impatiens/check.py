"""Independent residue and estimate checks, with no perfect-number assumption."""
from collections import Counter
from math import isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def row(A, p):
    # Return sign, modulus factor, lower and upper increments.
    if A % 2:
        return 1, 3, 8, 13
    return {1: (1, 15, 12, 18), 3: (-1, 3, 4, 12),
            5: (-1, 5, 5, 14), 7: (1, 1, 5, 10)}[p % 8]


def residues():
    counts = Counter()
    for p in range(17, 4097, 2):
        if not prime(p):
            continue
        for A in range(5):
            for k in range(1, 25):
                r = A*(p-1)+2*k+1
                e = p*r
                if r > 4*p or e < 65536:
                    continue
                sign, c, low, high = row(A, p)
                counts[A % 2, c] += 1
                R = sign << k
                assert e//2 == p//2*(r+A)+k
                assert pow(2, e//2, c*p) == R % (c*p)
                assert e < 4*p*p
                F, G = (1, 18) if sign > 0 else (4, 27)
                assert 4*F**2 * 2**(low-1) <= (8*c)**2
                assert 4*G**2 * 2**(high-9) <= (64*c)**2
                assert 4 * 2**max(low-1, high-9) <= (8*c)**2
    assert len(counts) == 5
    p, r = 2011, 4027
    assert prime(p) and prime(r) and r == 2*(p-1)+2*3+1
    assert pow(2, p*r//2, 3*p) == (-8) % (3*p)
    return sorted(counts.items())


def candidates():
    count = 0
    for k in range(1, 65):
        for sign in (-1, 1):
            R = sign << k
            F, G = (1, 18) if sign > 0 else (4, 27)
            for u in range(1, 160, 2):
                low = 1+2*((1 << (u//2))-R)**2
                high = 2**u+(1-(R << ((u+1)//2)))**2
                assert low % 8 == high % 8 == (1+2**u) % 8
                assert low-1 <= F * 2**max(u, 2*k+1)
                assert 8*high <= G * 2**(u+2*k)
                count += 1
    return count


if __name__ == "__main__":
    counts = residues()
    print("Residues by (A mod 2, c)", counts)
    print("Total residues", sum(n for _, n in counts))
    print("Pairs of quotient estimates", candidates())
