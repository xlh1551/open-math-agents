"""Cross-check the cost-two branch sizes by exact arithmetic."""
from functools import cache
from pathlib import Path
import re
from itertools import combinations
from math import prod, gcd
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions required")


def subsets(A):
    for k in range(len(A)+1):
        yield from combinations(A,k)


def prices():
    for t in (41, 53):
        for z in (11, 17, t):
            for w in (11, 17, 19, t, 79):
                M = 3*z*w
                for d in range(8, 14):
                    if 2**d < M < 2**(d+1) and 200*M*2**31 <= 363*2**d*(2**31+1):
                        yield z, (w,), 2**d


@cache
def factors(n):
    answer = []
    f = 2
    while f*f <= n:
        if n % f == 0:
            answer.append(f)
            while n % f == 0:
                n //= f
        f = 3 if f == 2 else f+2
    if n > 1:
        answer.append(n)
    return tuple(answer)


def eligible(q, weak):
    if q < 7 or q%3 != 1 or q in (19, 79):
        return False
    if weak:
        return pow(2,q-1,q) == pow(3,q-1,q) == 1
    return factors(q) == (q,)


def keep(z, A, U, b):
    B = 1 << b
    Q = 3*z*prod(A)
    if U >= Q:
        return False
    if b%2 == 0:
        return True
    den = 3*B*(B+1)
    loss = 2*(3*B*(len(A)+1)+B+1)
    return U*((1<<31)+1)*den >= (1<<31)*Q*max(den-loss,0)


def possible(r):
    if r <= 186 or r in (1627,7296403) or not eligible(r, True):
        return False
    a = {307:17,9811:5,23065723:142381,46131667:7,85983067:13}.get(r,3)
    t, rem = divmod(r-1,a)
    return bool(rem or pow(-2,a,r) == 1 or pow(-2,t,r) == 1)


def capped(values, cap):
    if cap == 0:
        return []
    if not values:
        return [1]
    q, rest = values[0], values[1:]
    return capped(rest, cap) + [q*u for u in capped(rest, cap//q)]


def advance(z, A, U, b, weak, crossings):
    B = 1 << b
    ordinary = []
    # Compare the bounded list generator with all finite subsets.
    for bound in (2*B, (2*B)//(4*z)):
        full = sorted(u for C in subsets(A) if (u := prod(C)) <= bound)
        assert full == sorted(capped(A[::-1], bound))
    for C in subsets(A):
        v = prod(C)
        r = 4*z*v-1
        if weak and B <= r < 2*B:
            assert not possible(r), (r, z, b)
        if B <= r < 2*B and eligible(r, False):
            for p in factors(r-1):
                if p >= 31 and p%6 == 1 and pow(-2,p,r) == 1:
                    assert r == 1627 and p == 271
                    crossings.add((r,p))
        if v > B:
            continue
        k = (2*B//v).bit_length()-1
        q = (v << k)-1
        assert k >= 1 and B <= q < 2*B
        if eligible(q, weak) and q not in A:
            ordinary.append(q)
    for X in subsets(ordinary):
        L = prod(q+1 for q in X)
        power = L & -L
        odd = L//power
        if prod(A)%odd:
            continue
        rest = [a for a in A if odd%a]
        after = tuple(sorted(rest + list(X)))
        assert L*prod(after) == power*prod(A)*prod(X)
        if keep(z, after, U*power, b+1):
            yield z, after, U*power


def literal(row):
    z, A, U = row
    assert U > 0 and U & (U-1) == 0
    entries = "{" + ",".join(map(str,A)) + "}" if A else "∅"
    return f"({z},{entries},{U.bit_length()-1})"



def below(row, weak):
    current = [row]
    reached = []
    crossings = set()
    for b in range(7,37):
        if not current:
            break
        reached.append(tuple(sorted(current)))
        current = [t for z,A,U in current for t in advance(z,A,U,b,weak,crossings)]
    assert not current
    return reached


initial = set(prices())
crossings = set()
for b in range(1,7):
    initial = {t for z,A,U in initial for t in advance(z,A,U,b,True,crossings)}
assert len(initial) == 121 and not crossings
depths = Counter()
work = {}
expected = {}
for i,row in enumerate(sorted(initial)):
    trace = below(row, True)
    assert trace == below(row, False)
    work[i] = (sum(map(len,trace)), sum(2**len(A) for layer in trace for z,A,U in layer))
    depths[len(trace)] += 1
    expected[i] = (literal(row), str(list(reversed(row[1]))).replace(" ",""), len(trace))
print("Number of rows by depth", sorted(depths.items()))
print("Three largest branches by number of subsets")
for i in sorted(work, key=lambda i: -work[i][1])[:3]:
    print(i, literal(sorted(initial)[i]), "nodes and subsets", work[i])
print("Total nodes and subsets", sum(t for t,a in work.values()), sum(a for t,a in work.values()))
assert sum(t for t,a in work.values()) == 2370
assert sum(a for t,a in work.values()) == 64694
assert depths[2] == 78 and depths[4] == 28 and depths[6] == 8

# Confirm that each certificate has the exact starting row and depth.
here = Path(__file__).resolve().parent
recorded = {}
pattern = (r"theorem avn_row(\d+) : AvnDead 7 (.+) := by\n"
           r"  apply avn_from_list \(xs:=(\[[0-9,]*\])\) \(fuel:=(\d+)\)")
for module in (here/"modules.txt").read_text().splitlines():
    for index, row, xs, fuel in re.findall(pattern, (here/(module+".lean")).read_text()):
        assert int(index) not in recorded
        recorded[int(index)] = (row, xs, int(fuel))
assert recorded == expected
print("Matched all", len(recorded), "starting triples, input lists and recursion depths")
