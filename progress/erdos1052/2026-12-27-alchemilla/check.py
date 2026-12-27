"""Small independent tests for the counting proof. Run with Python 3.8+."""
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Assertions required")


def primes_to(n):
    smallest = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if smallest[p] == p:
            for v in range(p*p, n+1, p):
                if smallest[v] == v:
                    smallest[v] = p
    return smallest


# Reduced parameters for the divisibility estimates. They do not meet
# the factorial growth assumptions of the general construction.
P, X, Y, x, J = 105, 17, 1, 7, 900
left = [8*(X+P*i) for i in range(1, J+1)]
right = [8*(Y+P*j)+1 for j in range(1, J+1)]
assert max(left) <= J*J
assert gcd(8*X*(8*X+8*Y+1)+(8*Y+1)**2, P) == 1
spf = primes_to(J)
medium = [p for p in range(x+1, J+1) if spf[p] == p and (8*P) % p]
total = 0
for p in medium:
    hits = sum(u % p == 0 for u in left)*sum(v % p == 0 for v in right)
    assert p*p*hits <= 4*J*J
    total += hits
assert x*total <= 4*J*J
good = mid = big = 0
for u in left:
    row = 0
    for v in right:
        d = gcd(u, v)
        if d == 1:
            good += 1
        elif any(d % p == 0 for p in medium):
            mid += 1
        else:
            assert d > J and gcd(d, 8*P) == 1
            row += 1
    assert row <= 1
    big += row
assert mid <= total and good+mid+big == J*J and 2*good >= J*J
print("Reduced square, primitive pairs and two excluded classes", good, mid, big)

# Encode each primitive pair by the primes where its ratio agrees
# with that of a fixed representative of its norm.
limit = 600
spf = primes_to(3*limit*limit)
fibers = {}
pairs = repeated = 0
for u in range(1, limit+1):
    for v in range(1, limit+1):
        if gcd(u, v) != 1 or (u-v) % 3 == 0:
            continue
        E = u*u + u*v + v*v
        if E not in fibers:
            n = E
            ps = []
            while n > 1:
                p = spf[n]
                assert p % 6 == 1
                ps.append(p)
                n //= p
                if n % p == 0:
                    repeated += 1
                while n % p == 0:
                    n //= p
            fibers[E] = (u, v, ps, set())
        a, b, ps, codes = fibers[E]
        code = tuple(p for p in ps if (u*b-a*v) % p == 0)
        assert code not in codes
        codes.add(code)
        assert len(codes) <= 2**len(ps)
        pairs += 1
peak = max(len(codes) for _, _, _, codes in fibers.values())
assert (pairs, len(fibers), peak) == (164306, 55211, 16) and repeated > 0
print("Primitive pairs, norms, largest multiplicity", pairs, len(fibers), peak)
print("Repeated prime factors across distinct norms", repeated)

cases = 0
for m in range(81):
    d = 64*(m+1)
    for x in (16, 256, 1 << (4*d)):
        for s in (d*x, d*x+1, 2*d*x-1, 4*d*x-1):
            a = s//2 - 16*x
            assert 16*x <= a and 2*a+20*x+12 <= s
            assert m*(s+1)+(x+1)*(m+1) <= 2*a*(m+1)
            if x == 16 and m <= 4:
                H = (1 << (s+1))-1
                count = (1 << (2*a)) // (1 << (x+1))
                assert H**m <= count**(m+1)
            cases += 1
print("Size and multiplicity budgets checked", cases)
