"""Integer checks for the prefix bounds and an exploratory tree search."""
from functools import cache
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import re

Q = 2**50
tests = 0
for small in combinations_with_replacement((7,13,31,121,1331,Q-1), 4):
    for size in range(8,16):
        big = tuple(Q+1+2*i for i in range(size))
        xs = small+big
        for i in range(5):
            tail = xs[i:]
            A, B = prod(tail), prod(x+1 for x in tail)
            u = tail[0]
            d = len(tail)
            gap = (B-A)*(Q+1)-19*B
            assert A < B
            if gap > 0:
                assert u < Q and A*(u+1) <= B*u
                assert gap*(u+1) <= (d-8)*B*(Q+1)
            tests += 1
print("Exact checks of the next minimum", tests)


# Exploratory search based on Carissa. The generation
# and exhaustiveness of this search have not been formalized in Lean.

# Trial division offers an alternative to exponentiation in a later
# exhaustive certificate. We allow the divisor itself.
TRIAL = [p for p in range(5, 114) if all(p%i for i in range(2,p))]


def accepts(x, mode):
    if mode == "trial":
        return all(x == p or x%p != 0 for p in TRIAL)
    if pow(2,x-1,x) != 1:
        return False
    return mode == "base2" or pow(3,x-1,x) == 1


def search(S, reuse, mode):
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
                    if accepts(x, mode):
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
                             free if reuse else tuple(p for p in free if z%p), False)
                x *= 121
        for x,v,a in possible(free,start,stop,slots-int(need11)):
            rest = free if reuse else tuple(p for p in free if a%p)
            walk(A*(x+1), B*x, remaining-v, x, rest+(x,), need11)

    for triple in combinations_with_replacement(S, 3):
        if not any(z%3 == 2 for z in triple):
            continue
        M = prod(triple)
        m = M.bit_length()
        walk(M, 1 << m, m, 1, (), True)
    return nodes, hits, biggest


source = Path(__file__).with_name("CarlinaTable.lean").read_text()
tables = source.split("def crlTable ")[1].split("def crlLabels")[0].split("else")
assert len(tables) == 2
for t, table in zip((41,53), tables):
    S = (11,17,19,t,79)
    prices = {prod(c) for c in combinations_with_replacement(S,3)
              if any(x%3 == 2 for x in c)}
    print("Support", S, "prices", len(prices))
    assert len(prices) == 31
    pairs = [(int(x),int(y)) for x,y in re.findall(r"\((\d+), (\d+)\)", table)]
    assert pairs == sorted((M, M.bit_length()) for M in prices)
    for reuse, mode in [(False,"both"), (True,"both"), (True,"base2"), (True,"trial")]:
        result = search(S, reuse, mode)
        print(mode, "reuse", reuse, "nodes, hits and largest upper bound", result)
        assert result[1] == 0
