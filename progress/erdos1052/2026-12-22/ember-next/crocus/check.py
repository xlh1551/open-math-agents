"""Integer tests of the determinant and the bit-to-remainder conversion."""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def determinant(i, w, h, q, x):
    k, s = 1 << i, 1 << w
    z = q*s - h*h
    y = k*z - x*h
    delta = x*x - 4*k*y
    a = y*y + delta*z
    diff = a - q*s*delta
    assert diff == k*(4*q*s*y - k*z*z - 2*y*z)
    assert diff % (4*k) == 2*k
    assert (z*y*delta) % 2
    if a == 0:
        assert w == i+1
        assert k*(z*z-8*q*y) == 2*(q*delta-y*z) != 0
    return a == 0


def identities():
    total = 0
    for i, w, h, q, x in product(range(2, 9), range(1, 12), range(1, 14, 2),
                                  range(-15, 16, 2), range(-31, 32, 2)):
        determinant(i, w, h, q, x)
        total += 1
    # Find exact cancellations by solving the remaining quadratic for x.
    zero = 0
    for i, h, q in product(range(2, 7), range(1, 100, 2), range(-99, 100, 2)):
        k = 1 << i
        z = 2*k*q - h*h
        m = h*h + 6*q*k
        if m >= 0 and isqrt(m)**2 == m:
            for rt in {isqrt(m), -isqrt(m)}:
                x, rem = divmod(z*(-h+rt), 2*q)
                if rem == 0 and x % 2:
                    assert determinant(i, i+1, h, q, x)
                    zero += 1
    assert zero > 0
    return total, zero


def binary():
    total = matched = 0
    for x in range(256):
        digits = f"{x:08b}"[::-1]
        for a in range(9):
            for v in range(9-a):
                for p in range(1, 10):
                    w = (1 << p) - 1
                    z = (x >> a) & w
                    t = w*(x % (1 << a)) - (z << a)
                    assert max(abs(t), abs(-w-t)) <= 1 << (a+p)
                    block = digits[a:a+v]
                    period = all(block[k] == block[k-p] for k in range(p, v))
                    modulus = 1 << (a+v)
                    assert period == ((w*x-t) % modulus == 0)
                    if period:
                        assert (w*(255-x) - (-w-t)) % modulus == 0
                        assert (w*(256-x) + t) % modulus == 0
                        matched += 1
                    total += 1
    return total, matched


def scales():
    total = 0
    for s in range(19, 1025):
        for e in [max(524599, 1 << s), (1 << (s+1))-1]:
            u = (e-1)//223
            j = (e+u)//2
            h = (e+15-s)//4 + 1
            assert 25*(j-h+6*(u+s+6)+2) < 7*e
            for width, denominator in [(16, 370), (17, 850)]:
                assert 125*((e+width-1)//width) >= 7*e+300*(e//denominator)
            total += 1
    return total


print("Determinants and forced cancellations", identities())
print("Segments and matches", binary())
print("Dyadic endpoints", scales())
