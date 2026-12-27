"""Exact computation for a proposed certificate. The Lean interface is separate."""
from functools import cache
from itertools import combinations
from math import prod, gcd
from pathlib import Path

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


def advance(z, A, U, b, weak, crossings):
    B = 1 << b
    ordinary = []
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


def verify_source(b, rows):
    path = "AuriniaStart.lean" if b <= 5 else "AuriniaSeven.lean"
    text = Path(__file__).with_name(path).read_text()
    entries = ",\n   ".join(map(literal, sorted(rows)))
    declaration = "def aurRows%d : Finset AurRow :=\n  {" % b + entries + "}"
    assert declaration in text


def check(weak):
    states = set(prices())
    counts = [len(states)]
    sizes = [1]
    crossings = set()
    print("Initial states", len(states))
    for b in range(1, 37):
        states = {n for z,A,U in states for n in advance(z,A,U,b,weak,crossings)}
        counts.append(len(states))
        if b+1 <= 7:
            verify_source(b+1, states)
        sizes.append(max([len(A) for z,A,U in states], default=0))
    print("Counts for b = 1 to 37", counts)
    print("Maximum width", max(sizes), "possible root and index", sorted(crossings))
    assert crossings == {(1627,271)} and not states
    return counts


print("Trial division")
exact = check(False)
print("Necessary congruences on ordinary vertices")
relaxed = check(True)
assert exact == relaxed
assert exact[:7] == [20,20,34,46,53,108,121]
assert max(exact) == 317 and sum(exact[1:]) == 2631
v = 115417966565804897
assert ((2**271+1)//3)%v == 0 and v%3 == 2 and gcd(v,2*11*17*19*41*53*79) == 1
print("The exceptional index fails the divisor test.")
