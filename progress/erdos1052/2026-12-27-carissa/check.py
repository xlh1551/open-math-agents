"""Independent checks on the cost-three window, sizes and ratio bound."""
from itertools import combinations_with_replacement, product
from math import prod
from functools import cache

Q = 1 << 50
assert (2**19) * Q**19 < 2**1024
for t in [41, 53]:
    S = [11, 17, 19, t, 79]
    prices = [prod(r) for r in combinations_with_replacement(S, 3)]
    assert len(set(prices)) == 35
    windows = set()
    for M in prices:
        m = M.bit_length()
        assert M < 2**m < 2*M
        assert 11 <= m <= 19 and m-8 <= 11
        windows.add(m)
    print("Support", S, "prices", len(prices), "dyadic exponents", sorted(windows))
    for p in S[1:]:
        for j in range(1, 31):
            assert p**(256*j) >= 2**1024
            for q in S:
                assert (pow(p, 256*j, q)+1) % q != 0

samples = 0
for k in range(8,20):
    for ell in range(20-k):
        for step, offset in product([0,1,23,2**128], [0,1,2**20]):
            xs = [Q+offset+step*i for i in range(k)]
            a, b = prod(xs), prod(x+1 for x in xs)
            m = max(11, k+ell)
            assert ell+8 <= m <= 19 and ell <= 11
            assert 0 < b-a and (b-a)*(Q+1) <= (m-ell)*b
            assert (b-a)*2**44 < b
            samples += 1
print("Tail tests including ties and large gaps", samples)

# Exploratory search. This supplements the Lean lemmas. The generation
# and exhaustiveness of this search have not been formalized in Lean.

def search(S):
    nodes = hits = biggest = 0

    @cache
    def smooth(bound):
        # Products supported on S. Keep an extra factor of two in the
        # bound so that rounded logarithms share the same cache key.
        acc = [1]
        for p in S:
            for a in acc:
                if a*p <= 1 << bound:
                    acc.append(a*p)
        return sorted(acc)

    def possible(free, start, stop, bits):
        # y=x+1 divides 2^bits times a product of already seen primes
        # times an arbitrary S-smooth number.
        partial = [1]
        for p in free:
            partial += [a*p for a in partial if 2*a*p <= stop+1]
        for a in partial:
            for v in range(1, bits+1):
                base = a << v
                if base > stop+1:
                    break
                for z in smooth(((stop+1)//base).bit_length()):
                    x = base*z-1
                    if x > stop:
                        break
                    if x < start or x%6 != 1 or x in S:
                        continue
                    if pow(2,x-1,x) == 1 and pow(3,x-1,x) == 1:
                        yield x, v, a

    def walk(A, B, remaining, prev, free, need11):
        nonlocal nodes, hits, biggest
        nodes += 1
        slots = remaining-8
        if A >= B or slots < int(need11):
            return
        gap = B-A
        margin = gap*(Q+1)-19*B
        if margin <= 0:
            hits += 1
            return
        if slots == 0:
            return
        start = max(prev+1, (A+gap-1)//gap)
        stop = min(Q-1, (slots*B*(Q+1))//margin-1)
        if start > stop:
            return
        biggest = max(biggest,stop)
        if need11:
            x = 121
            while x <= stop:
                if x >= start:
                    # v2(11^(2j)+1) = 1. Check that its odd part
                    # uses only S and the unused ordinary primes.
                    z = (x+1)//2
                    for p in S:
                        while z%p == 0:
                            z //= p
                    if prod(free)%z == 0:
                        walk(A*(x+1), B*x, remaining-1, x,
                             tuple(p for p in free if z%p), False)
                x *= 121
        for x,v,a in possible(free,start,stop,slots-int(need11)):
            rest = tuple(p for p in free if a%p)
            walk(A*(x+1), B*x, remaining-v, x, rest+(x,), need11)

    for triple in combinations_with_replacement(S, 3):
        M = prod(triple)
        m = M.bit_length()
        walk(M, 1 << m, m, 1, (), True)
    return nodes, hits, biggest


for t in (41,53):
    result = search((11,17,19,t,79))
    print("Exploratory search", t, "nodes, hits and largest upper bound", result)
    assert result[:2] == (19217 if t == 41 else 6500, 0)
