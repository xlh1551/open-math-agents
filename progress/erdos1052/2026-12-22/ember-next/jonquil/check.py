"""Check the elementary congruences and ratio bounds at synthetic upper widths."""
from math import isqrt


def check():
    small = intervals = nonempty = 0
    assert 9 % 15 != 1 and 2*(9-1) < 64
    for v in range(2, 130):
        U = 1 << v
        for sign in [-1, 1]:
            T = U+sign
            assert 2*(T*T-1) < 1 << (2*v+2)
            assert (T*T-1) % (1 << (v+1)) == 0
            assert (T*T % 15 == 1) == (sign == -1 and v % 4 == 1)
            small += 1
        if v % 4 != 1:
            continue
        T = U-1
        assert 3*U*U+4 < 4*T*T < 4*U*U
        for k in range(1, 42, 2):
            t = v+k
            B = 1 << (2*t-1)
            Z = 1 << (2*k+1)
            assert t % 2 == 0 and Z*U*U == 4*B
            q = B+T*T
            assert B < q < 2*B
            for w in (2*k+1, 2*k+9, 2*k+2*v+4, 2*k+2*v+20):
                X = 1 << w
                # Smallest and largest integers in the open band.
                first = 1+isqrt(((q-1)*X*X)//B)
                last = isqrt((q*X*X-1)//B)
                intervals += 1
                if first <= last:
                    assert X < Z*(first-X) <= Z*(last-X) < 2*X
                    assert (2*k+1) % 4 == 3
                    nonempty += 1
    print("Low remainders", small)
    print("Open bands, nonempty", intervals, nonempty)


if __name__ == "__main__":
    check()
