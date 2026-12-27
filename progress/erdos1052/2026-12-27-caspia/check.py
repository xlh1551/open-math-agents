"""Independent enumeration of the Caspia inequalities with exact integers."""
from collections import Counter
from itertools import combinations_with_replacement
from math import prod, isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

CUTOFF = 1 << 50
Q = CUTOFF + 1
TRIAL = [p for p in range(5, 114) if all(p % k for k in range(2, isqrt(p)+1))]


def search(t):
    support = (11, 17, 19, t, 79)
    assert [p for p in support if p % 6 == 1] == [19, 79]
    stats = Counter()
    counts = Counter()
    nodes = Counter()
    prices = sorted(prod(xs) for xs in combinations_with_replacement(support, 3)
                    if any(p % 3 == 2 for p in xs))
    assert len(prices) == len(set(prices)) == 31

    def walk(xs):
        counts[len(xs)] += 1
        nodes[M] += 1
        # Reconstruct all state fields from the prefix rather than passing
        # running values down the tree.
        shifted = prod(q+1 for q in xs)
        paid = (shifted & -shifted).bit_length() - 1
        d = m - paid
        A, B = M*shifted, (1 << m)*prod(xs)
        assert len(xs) < 10 and all(x < y for x, y in zip(xs, xs[1:]))
        if A >= B or d < 10:
            stats["contradiction"] += 1
            return
        g = (B-A)*Q - 19*B
        if g <= 0:
            stats["unresolved"] += 1
            return
        # Range for q itself. The upper bound is on q+1.
        lo = max(1 + (xs[-1] if xs else 1), (A + (B-A) - 1)//(B-A))
        hi = min(CUTOFF, (d-10)*B*Q//g) - 1
        if lo > hi:
            stats["empty interval"] += 1
            return
        odds = {1}
        for p in xs:
            odds.update([z*p for z in odds if 2*z*p <= hi+1])
        for p in support:
            old = tuple(odds)
            u = p
            while 2*u <= hi+1:
                odds.update(z*u for z in old if 2*z*u <= hi+1)
                u *= p
        options = set()
        for odd in odds:
            for i in range(1, d-9):
                y = odd << i
                if y > hi+1:
                    break
                stats["generated"] += 1
                q = y-1
                if lo <= q and q % 6 == 1 and q not in support:
                    if all(q == p or q % p != 0 for p in TRIAL):
                        assert A*y <= B*q and g*y <= (d-10)*B*Q
                        options.add(q)
        if not options:
            stats["sieve or support"] += 1
        for q in sorted(options):
            walk(xs + (q,))

    for M in prices:
        m = M.bit_length()
        assert 11 <= m <= 19 and M < (1 << m) < 2*M
        walk(())
    print(f"t={t}, starting pairs={len(prices)}, prefixes={sum(counts.values())}")
    print("Prefixes by length", sorted(counts.items()))
    print("Largest subtree", nodes.most_common(1)[0])
    print("Generated shifts", stats["generated"], "unresolved", stats["unresolved"])
    assert stats["unresolved"] == 0
    return sum(counts.values()), stats["generated"]


assert search(41) == (509, 15453)
assert search(53) == (177, 2291)
