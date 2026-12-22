"""Check path prefixes and the induced congruences independently."""
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def path(c, h):
    x = (1 << h) - 1
    nodes = [x]
    for v in reversed(c):
        x = (x << v) - 1
        nodes.append(x)
    nodes.reverse()
    return nodes


def steps():
    paths = cuts = 0
    for size in range(1, 7):
        for c in product((1, 2, 3, 5, 9), repeat=size):
            for h in (3, 5, 7, 13):
                nodes = path(c, h)
                d = nodes[0]
                j = d.bit_length()
                assert j == sum(c)+h
                a = length = 0
                for v, x, child in zip(c, nodes, nodes[1:]):
                    b = a + v
                    assert d+length == x << a
                    t = length + (1 << a)
                    assert d+t == child << b
                    assert b <= j-h
                    assert 0 < t < (1 << (a+1))
                    assert ((1 << j)-d-t) % (1 << b) == 0
                    cuts += 1
                    a, length = b, t
                paths += 1
    return paths, cuts



def binary_recovery(R, L, f, P):
    if not P:
        return 0, 0
    b = P.bit_length()-1
    m = P - (1 << b)
    a = max(0, m.bit_length()-1)
    S, V = binary_recovery(R, L, f, m)
    if b <= a+f+3:
        V += 1 << b
    else:
        c = L - (b-a-3)//2
        y = (R % (1 << c)).bit_length()-1
        t = L-y
        assert a+t+2 <= b <= a+2*(t+1)
        S += 1 << (b+y)
        V += (1 << b) - (1 << (b-t-1))
    assert S + (V << (L+1)) == P << (L+1)
    assert S <= R*P
    assert (R*P-S).bit_count() <= R.bit_count()*P.bit_count()
    assert b <= (f+3)*P.bit_count()+2*V.bit_count()
    return S, V


def recoveries():
    # Test the recovery step on squares with a small positive correction.
    # Only use integers that satisfy its required suffix bound.
    cases = long_gaps = 0
    for f in range(1, 10):
        for L in range(4*f+4, 4*f+84):
            for B in range(1, 1 << f):
                target = B << (2*L-f)
                U = isqrt(target-1)
                if not U % 2:
                    U -= 1
                R = (1 << L)-U
                delta = target-U*U
                assert 0 < delta <= 1 << (L+f+1)
                assert 2*L <= U.bit_count()*(U.bit_count()+1)+4*f+2
                if any(L+1-(R % (1 << c)).bit_length() > max(f+1, 2*(L-c)+1)
                       for c in range(1, L+1)):
                    continue
                M = L-f-1
                P = R % (1 << M) - 1
                S, V = binary_recovery(R, L, f, P)
                assert (R*R-S+delta-1) % (1 << (2*L-f)) == ((V+1) << (L+1))-1
                r = R.bit_count()
                assert V.bit_count() <= r*r+f
                assert L <= 4*f+3+(f+3)*r+2*r*r
                cases += 1
                long_gaps += int(S > 0)
    assert long_gaps
    return cases, long_gaps


def scales():
    total = 0
    for s in range(19, 513):
        for e in (max(524599, 1 << s), (1 << (s+1))-1):
            for g in sorted({3, (s-12)//2, s-12}):
                # Largest u allowed by the strict quadratic and linear tests.
                u = min((e-1)//223, (g+isqrt(g*g+24*e*g))//4)
                if 2*u*u >= (3*e+u)*g:
                    u -= 1
                assert 2*u*u < (3*e+u)*g and 223*u < e
                N = isqrt(12*e//25)
                r = isqrt(e//(12*g))
                assert 2*N*(N+1)+6*u+3*g+4 < e
                assert 10*u+7*g+12+2*u*r+2*(g+6)*r+8*r*r < e
                total += 1
    return total


print("Square recoveries and nonzero subtractions", recoveries())
print("Extremal node count checks", scales())
print("Paths and internal cuts", steps())


def multipliers():
    # Exact small DaffodilData instances. They need not come from a forest.
    tested = 0
    for f in range(1, 5):
        for L in range(f+1, 13):
            for l in range(2*f+1):
                j = 2*L+l-f
                M = 1 << l
                for D in range((1 << (L-f-1)) | 1, 1 << L, 2):
                    for q in range(1, 1 << f, 2):
                        A = M*D*D+q*D
                        k = (-A) % (1 << j)
                        if not 0 < k <= 1 << (2*f):
                            continue
                        B = (A+k) >> j
                        for p in range(4):
                            for W in range(1, 1+(1 << p), 2):
                                U, F, J = W*D, f+2*p, L+p
                                R = (1 << J)-U
                                n, r = U.bit_count(), R.bit_count()
                                assert M*U*U+W*q*U+W*W*k == W*W*B << j
                                assert j+F == l+2*J
                                assert n+r == J+1
                                assert 2*J <= n*(n+1)+4*F+2
                                assert J <= 4*F+3+(F+3)*r+2*r*r
                                tested += 1
    return tested


print("Small multiplier instances", multipliers())
