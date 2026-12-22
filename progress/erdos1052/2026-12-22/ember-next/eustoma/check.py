"""Small exact-integer tests for the comparisons and congruences in Eustoma."""
from math import isqrt


def low_cases():
    count = 0
    for u in range(1, 26, 2):
        t = (u + 1) // 2
        for r in range(-min(1500, 2**(u - t) - 1), min(1500, 2**(u - t) - 1) + 1):
            k = abs(2**t * r)
            T = abs(1 - 2**t * r)
            if not k or T % 3:
                continue
            power = k & -k
            v = power.bit_length() - 1
            assert t <= v < u and 2*k < power**2
            L = power**2 + (-2*k if r > 0 else 2*k)
            assert 0 < L < 2*power**2 and L % (2*power) == 0
            assert (T**2 - 1 - L) % (4*power**2) == 0
            assert L % 3 != 0
            count += 1
    return count


def high_cases():
    count = 0
    for u in range(1, 14, 2):
        B = 2**u
        for k in range(u + 1, u + 7):
            U, P, Z = 2**k, 2**(k+1-u), 2**(u+4)
            for T in sorted(set(range(U//2-3, U//2+4)) | set(range(U-4, U+2))):
                q = B + T*T
                if T < 0 or not U**2 < 4*q < 4*U**2:
                    continue
                X = P*T
                assert U <= 2*T and T < U
                assert (X+1)**2 + 1 <= P**2*q < (X+2)**2
                for error in (0, 1, Z*Z-1):
                    val = Z*Z*P*P*q - error
                    assert ((X+1)*Z)**2 < val < ((X+2)*Z)**2
                    assert (X+1)*Z <= isqrt(val) < (X+2)*Z
                    count += 1
    return count


def offsets():
    count = 0
    for e in range(1, 121, 6):
        for T in range(1, 49, 2):
            for c in range(1, 121):
                if (T*T - c*e) % 8 == 1 and (T*T - c*e) % 3 == 0:
                    assert c % 24 == (0 if T % 3 == 0 else 16) and c >= 16
                    count += 1
    return count


def windows():
    count = 0
    for L, n, M in ((4, 26, 23170), (2, 30, 92681)):
        assert L**2 + 2*(L*M+1)**2 <= 16*L**2*2**n < L**2 + 2*(L*(M+1)+1)**2
        for u in range(3 if L == 4 else 1, 202, 4):
            for R in (-M, -M+1, 0, 1, M):
                assert 2**u + (1 - 2**((u+1)//2)*R)**2 <= 16*2**(u+n)
                count += 1
    return count


if __name__ == "__main__":
    print("Low residues, high comparisons, offsets, endpoints",
          low_cases(), high_cases(), offsets(), windows())
