"""Small-index exclusions and exact arithmetic checks for retained cost."""
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Assertions required")

# Paths from FiveNoFiveIndices*, FiveNoFiveStops2,
# FiveNoFiveComplementIndices and FiveNoFiveSmallIndices.
# Last entries are forbidden divisors. They need not be prime.
chains = {13: [2731, 683],
          19: [174763, 43691],
          31: [715827883, 178956971],
          37: [25781083, 6445271],
          43: [2932031007403, 733007751851],
          61: [768614336404564651, 192153584101141163],
          67: [7327657, 281833, 3437],
          73: [1753, 877, 439, 5],
          79: [201487636602438195784363, 50371909150609548946091],
          97: [971],
          103: [415141630193],
          109: [104124649, 5],
          127: [56713727820156410577229101238628035243, 251],
          139: [4506937, 132557],
          151: [18717738334417, 2351],
          157: [17751783757817897],
          163: [1023398150341859]}

# Lucas witnesses and complete factorizations of q-1.
certificates = {2731: [3, {2: 1, 3: 1, 5: 1, 7: 1, 13: 1}],
                174763: [17, {2: 1, 3: 2, 7: 1, 19: 1, 73: 1}],
                715827883: [5, {2: 1, 3: 1, 7: 1, 11: 1, 31: 1, 151: 1, 331: 1}],
                116131: [2, {2: 1, 3: 1, 5: 1, 7: 2, 79: 1}],
                25781083: [5, {2: 1, 3: 1, 37: 1, 116131: 1}],
                5419: [3, {2: 1, 3: 2, 7: 1, 43: 1}],
                2932031007403: [3, {2: 1, 3: 1, 7: 2, 43: 1, 127: 1, 337: 1, 5419: 1}],
                1321: [13, {2: 3, 3: 1, 5: 1, 11: 1}],
                768614336404564651: [3, {2: 1, 3: 1, 5: 2, 7: 1, 11: 1, 13: 1, 31: 1, 41: 1, 61: 1, 151: 1, 331: 1, 1321: 1}],
                7327657: [19, {2: 3, 3: 2, 7: 2, 31: 1, 67: 1}],
                11743: [3, {2: 1, 3: 1, 19: 1, 103: 1}],
                281833: [5, {2: 3, 3: 1, 11743: 1}],
                1753: [7, {2: 3, 3: 1, 73: 1}],
                877: [2, {2: 2, 3: 1, 73: 1}],
                8191: [17, {2: 1, 3: 2, 5: 1, 7: 1, 13: 1}],
                121369: [7, {2: 3, 3: 1, 13: 1, 389: 1}],
                22366891: [3, {2: 1, 3: 2, 5: 1, 7: 1, 13: 1, 2731: 1}],
                201487636602438195784363: [3, {2: 1, 3: 1, 7: 1, 79: 1, 2731: 1, 8191: 1, 121369: 1, 22366891: 1}],
                751: [3, {2: 1, 3: 1, 5: 3}],
                104124649: [7, {2: 3, 3: 1, 53: 1, 109: 1, 751: 1}],
                92737: [5, {2: 6, 3: 2, 7: 1, 23: 1}],
                1289: [6, {2: 3, 7: 1, 23: 1}],
                649657: [5, {2: 3, 3: 2, 7: 1, 1289: 1}],
                699053: [2, {2: 2, 174763: 1}],
                77158673929: [11, {2: 3, 3: 3, 7: 1, 73: 1, 699053: 1}],
                56713727820156410577229101238628035243: [3, {2: 1, 3: 2, 7: 2, 19: 1, 43: 1, 73: 1, 127: 1, 337: 1, 5419: 1, 92737: 1, 649657: 1, 77158673929: 1}],
                4506937: [11, {2: 3, 3: 1, 7: 1, 139: 1, 193: 1}],
                683: [5, {2: 1, 11: 1, 31: 1}],
                1367: [5, {2: 1, 683: 1}],
                18717738334417: [5, {2: 4, 3: 2, 11: 1, 19: 1, 23: 1, 131: 1, 151: 1, 1367: 1}]}


def small_prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q)+1))


seen = set()


def check_prime(q):
    if q < 500:
        assert small_prime(q)
        return
    if q in seen:
        return
    a, factors = certificates[q]
    assert q > 1 and prod(r**k for r, k in factors.items()) == q-1
    assert pow(a, q-1, q) == 1
    for r, k in factors.items():
        assert 1 < r < q and k > 0
        check_prime(r)
        assert pow(a, (q-1)//r, q) != 1
    seen.add(q)


assert set(chains) == {p for p in range(13, 164) if p % 6 == 1 and small_prime(p)}
for extra in (41, 53):
    base = {2, 11, 17, 19, extra, 79}
    for p, path in chains.items():
        x, remainder = divmod(2**p+1, 3)
        assert remainder == 0
        for q in path[:-1]:
            check_prime(q)
            # Closure forces q into T. Its successor is now on the
            # left-hand side of the balance, so we may continue.
            assert x % q == 0 and q not in base and q % 3 == 1
            x = q+1
        # Every prime factor of the last divisor would have to be in
        # T, so their product with multiplicity must be 1 modulo 3.
        d = path[-1]
        assert x % d == 0 and gcd(d, prod(base)) == 1 and d % 3 == 2
    print("Support with", extra, "excluded indices", *sorted(chains))
assert seen == set(certificates)
print("Verified Lucas certificates", len(seen))

# A direct check of both exponent transitions with the terminal cost z.
tests = 0
for y in range(1, 101):
    for x in range(1, y+1):
        for z in range(1, x+1):
            assert (1+y-x)*2**(x-z) <= 2**(y-z)
            if x < y:
                assert 2**(x-z)+1 <= 2**(y-z)
            assert 2**z * 2**(y-z) == 2**y
            tests += 1
print("Retained cost triples", tests)
