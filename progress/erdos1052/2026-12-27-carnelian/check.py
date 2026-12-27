"""Independent arithmetic checks. The final search is exploratory."""
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def small_prime(p):
    assert p >= 2
    return all(p % d for d in range(2, isqrt(p) + 1))


# Each witness has order p-1 modulo p. Use trial division for small leaves.
known = set()


def lucas(p, a, factors):
    assert prod(q ** e for q, e in factors.items()) == p - 1
    assert pow(a, p - 1, p) == 1
    for q in factors:
        assert q in known or (q < 100 and small_prime(q))
        assert gcd(pow(a, (p - 1)//q, p) - 1, p) == 1
    known.add(p)


lucas(523, 2, {2: 1, 3: 2, 29: 1})
lucas(156901, 6, {2: 2, 3: 1, 5: 2, 523: 1})
lucas(46146251, 6, {2: 1, 5: 4, 19: 1, 29: 1, 67: 1})
lucas(316955440822738177, 5, {2: 8, 3: 2, 19: 1, 156901: 1, 46146251: 1})
print("Lucas certificates checked", sorted(known))

chains = [
    (7321, 523, 131),
    (6304673,),
    (51329,),
    (257,),
    (316955440822738177, 251),
    (15361, 7681, 23),
    (15190529,),
    (1578535964835518545627495431146947018052208210150401,),
    (42237203863381694192672035203997697,),
]
for j, path in enumerate(chains, 2):
    a = 2**j
    assert pow(11, a, path[0]) == path[0] - 1
    for p, q in zip(path, path[1:]):
        assert p > 79 and (p in known or small_prime(p))
        assert (p + 1) % q == 0
    v = path[-1]
    assert gcd(v, 2*11*17*19*41*53*79) == 1 and v % 3 == 2
    print("Exponent", a, "chain", *path)
assert 2*a == 2048
assert 11**512 >= 2**1024 and 17**256 >= 2**1024
assert 2**19 * (2**50)**19 < 2**1024
assert 19 - 2*5 == 9
print("Checked height, root bound and nine remaining slots")


# Explore the prefix inequalities with no restriction on reusing an earlier
# ordinary prime across distinct shifts. This computation is not a Lean proof.
def explore(t):
    support = (11, 17, 19, t, 79)
    cutoff = 2**50
    Q = cutoff + 1
    starts = [prod(xs) for xs in combinations_with_replacement(support, 3)
              if any(p % 3 == 2 for p in xs)]
    assert len(set(starts)) == len(starts) == 31
    states = [(M, 1 << M.bit_length(), M.bit_length(), ()) for M in starts]
    visits = unresolved = 0
    while states:
        A, B, d, prior = states.pop()
        visits += 1
        if A >= B or d < 10:
            continue
        gap = (B-A)*Q - 19*B
        if gap <= 0:
            unresolved += 1
            continue
        lo = max((prior[-1] if prior else 1) + 1, (B-1)//(B-A))
        hi = min(cutoff, (d-10)*B*Q//gap)
        if hi <= lo:
            continue
        # Enumerate shifts y = q+1, with lo <= q, y <= hi.
        options = {1}
        for p in prior:
            options.update([z*p for z in options if z*p <= hi])
        for p in support:
            power = p
            old = tuple(options)
            while power <= hi:
                options.update(z*power for z in old if z*power <= hi)
                power *= p
        for i in range(1, d-9):
            for odd in options:
                y = odd << i
                if not lo < y <= hi:
                    continue
                q = y-1
                if q % 6 != 1 or q in support:
                    continue
                if any(q != h and q % h == 0 for h in range(5, 114, 2)):
                    continue
                states.append((A*y, B*q, d-i, prior+(q,)))
    print("Exploratory support", t, "prefixes", visits, "unresolved", unresolved)
    return visits, unresolved


assert explore(41) == (509, 0)
assert explore(53) == (177, 0)
