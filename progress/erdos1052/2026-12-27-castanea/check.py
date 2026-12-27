"""Check Lucas witnesses, shift divisibility, and the terminal obstructions."""
from math import gcd, prod, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

certified = set()


def prime(n):
    if n in certified:
        return True
    assert n <= 151681
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def lucas(n, a, factors):
    assert all(prime(q) and k > 0 for q, k in factors)
    assert n-1 == prod(q**k for q, k in factors)
    assert pow(a, n-1, n) == 1
    assert all(gcd(pow(a, (n-1)//q, n) - 1, n) == 1 for q, k in factors)
    certified.add(n)


lucas(1289, 6, [(2,3),(7,1),(23,1)])
lucas(10313, 3, [(2,3),(1289,1)])
lucas(1087, 3, [(2,1),(3,1),(181,1)])
lucas(4349, 2, [(2,2),(1087,1)])
lucas(8699, 2, [(2,1),(4349,1)])
lucas(30707471, 7, [(2,1),(5,1),(353,1),(8699,1)])
lucas(61414943, 5, [(2,1),(30707471,1)])
lucas(234850742033, 3, [(2,4),(239,1),(61414943,1)])
lucas(15939757728663263586608161, 26, [(2,5),(3,1),(5,1),(7,1),(17,1),(29,2),(137,1),(10313,1),(234850742033,1)])
lucas(31879515457326527173216321, 26, [(2,6),(3,1),(5,1),(7,1),(17,1),(29,2),(137,1),(10313,1),(234850742033,1)])
lucas(232073, 3, [(2,3),(29009,1)])
lucas(31129845205681, 19, [(2,4),(3,3),(5,1),(13,1),(17,1),(281,1),(232073,1)])
print(len(certified), "Lucas witnesses checked")

# For exponent 2, 4, ..., 128 list the first divisor of s^a + 1.
rows = {
    17: [5, 41761, 18913, 257, 1409, 769, 3329],
    19: [181, 3833, 15073, 97, 151681, 36097, 257],
    41: [29, 137, 234850742033, 31879515457326527173216321,
         31468795771145892353, 120577, 257],
    53: [5, 232073, 31129845205681, 136593761, 3283525959862263846587393, 72577, 257],
    79: [3121, 1097, 97, 1021793, 449, 257, 769],
}
chains = {
    769: [5], 15073: [7537, 3769, 5], 151681: [149], 36097: [18049, 5],
    31879515457326527173216321: [15939757728663263586608161, 80761, 3671],
    120577: [60289, 5], 31129845205681: [5743, 359], 72577: [3299],
}
fork = {181: 13, 3121: 223, 41761: 13}
excluded = 2*11*17*19*41*53*79
for s, row in rows.items():
    assert len(row) == 7
    for j, v in enumerate(row, 1):
        assert pow(s, 2**j, v) == v-1
        if v in fork:
            q = fork[v]
            assert prime(v) and v > 79 and prime(q) and gcd(q, excluded) == 1
            assert v != q and (v+1) % 7 == 0 and (q+1) % 7 == 0
            # In the 41761 case the second prime requires 13 | n.
            if v != 41761:
                assert (v+1) % q == 0
            else:
                assert (s, j, q) == (17, 2, 13)
        elif v in (97, 18913):
            assert prime(v) and v > 79 and (v+1) % 49 == 0
        else:
            for q in chains.get(v, ()):
                assert prime(v) and v > 79 and (v+1) % q == 0
                v = q
            assert v % 3 == 2 and gcd(v, excluded) == 1
    print("Base", s, "checked", len(row), "levels")
assert 17**4+1 == 2*41761
print("The level 4 obstruction at base 17 uses 13 dividing n.")
