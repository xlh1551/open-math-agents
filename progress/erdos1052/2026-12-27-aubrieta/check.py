"""Exact arithmetic for the cost bounds and cost-two search by dyadic layers.

This is a finite computation in Python. No Lean theorem depends on its output.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Assertions required")

SUPPORTS = [(11, 17, 19, t, 79) for t in (41, 53)]
H = 1 + Q(1, 2**31)


@lru_cache(None)
def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % f for f in range(3, isqrt(n)+1, 2))


@lru_cache(None)
def factors(n):
    result = []
    f = 2
    while f*f <= n:
        if n % f == 0:
            result.append(f)
            while n % f == 0:
                n //= f
        f = 3 if f == 2 else f+2
    if n > 1:
        result.append(n)
    return tuple(result)


@lru_cache(None)
def state(D, w):
    X = prod(q+1 for q in D)
    P = prod(D)
    assert (w*P) % (X // (X & -X)) == 0
    heads = tuple(q for q in D if X % q)
    c = int(X % w == 0)
    return heads, c, Q(P, X)


def passes(row, b):
    S, z, w, d, D = row
    heads, c, ratio = state(D, w)
    loss = 2*(Q(len(heads)+2-c, 2**b+1) + Q(1, 3*2**b))
    x = Q(2**d, 3*z*w)
    return x < ratio and ratio*(1-loss) <= H*x


def products(numbers, limit):
    # All squarefree products up to limit, including 1.
    yield 1
    for i, a in enumerate(numbers):
        if a > limit:
            break
        for b in products(numbers[i+1:], limit//a):
            yield a*b


def extensions(candidates, start=0, used=1):
    # Ordinary children and the extra charge may each be used once.
    yield ()
    for i in range(start, len(candidates)):
        q, odd = candidates[i]
        if gcd(used, odd) == 1:
            for rest in extensions(candidates, i+1, used*odd):
                yield (q,) + rest


seen = set()


def exclude_root(r, S, z, w):
    # At a first occurrence the designated root must be 3 mod 8.
    # Its order of -2 is p, a prime divisor of r-1.
    for p in factors(r-1):
        if p < 31 or p%6 != 1 or pow(-2, p, r) != 1:
            continue
        assert prime(p) and r > 2*p
        seen.add((r, p, z, w))
        assert p == 271, (r, p, S, z, w)
        # Divisor witness from FiveSuccessorTransferIndices110.
        # It divides U(p), avoids S and has a forbidden prime factor.
        a = 115417966565804897
        assert a%3 == 2 and gcd(a, 2*prod(S)) == 1
        assert ((2**p+1)//3)%a == 0


def grow(row, b):
    S, z, w, d, D = row
    heads, c, _ = state(D, w)
    available = sorted(heads + (() if c else (w,)))
    candidates = []
    # Every odd factor of q+1 is below 2^b for 2^b <= q < 2^(b+1).
    # If q is the designated paid root it consumes z as well as
    # possibly w. This also allows w=z and both charges on q.
    for u in products(available, 2**b):
        r = 4*z*u-1
        if 2**b <= r < 2**(b+1) and r%3 == 1 and r not in S and prime(r):
            exclude_root(r, S, z, w)
        # For a given odd u, exactly one power of two times u lies
        # in (2^b, 2^(b+1)]. This includes the Mersenne option u=1.
        a = b+1 - (u-1).bit_length()
        q = (u << a)-1
        assert a >= 1 and 2**b <= q < 2**(b+1)
        if q%3 == 1 and q not in S and prime(q):
            candidates.append((q, u))
    candidates.sort()
    for add in extensions(candidates):
        yield S, z, w, d, D+add


def initial(S):
    # The first layer starts below the minimum ordinary prime 7.
    return [(S,z,w,d,()) for z in S if z%3 == 2 for w in S
            for d in range(8, 14) if 200 <= 2**d < 3*z*w]


# A second enumeration builds D in increasing prime order from scratch.
# Compare complete sets of surviving tuples at four cutoffs.
def choices(S, b, w):
    # A prime q to be included must have all ordinary odd children
    # present already. Extend in increasing order, using w at most once.
    # H contains precisely those ordinary vertices still available.
    # At a leaf of the search X(D) divides 2^(b |D|) times w times prod D.
    primes = [q for q in range(7, 2**b) if q%3 == 1 and q not in S and prime(q)]

    # q+1 has no odd factors outside the smaller pool and w.
    admitted = []
    available = w
    for q in primes:
        if (2**b * available)%(q+1) == 0:
            admitted.append(q)
            available *= q
    primes = admitted

    def extend(i, D, H, spare, X):
        assert (prod(D)*w*2**(b*len(D)))%X == 0
        assert H == {q for q in D if X%q}
        yield D, len(H), int(spare == 1), Q(prod(D), X)
        for j in range(i, len(primes)):
            q = primes[j]
            rest = q+1
            while rest%2 == 0:
                rest //= 2
            if (prod(H)*spare)%rest:
                continue
            left = 1 if rest%spare == 0 else spare
            available = {t for t in H if rest%t} | {q}
            yield from extend(j+1, D+(q,), available, left, X*(q+1))

    yield from extend(0, (), set(), w, 1)


def screen(S, b):
    survivors = set()
    cases = 0
    hits = 0
    sizes = []
    for w in S:
        pool = list(choices(S, b, w))
        sizes.append(len(pool))
        for z in S:
            if z%3 != 2:
                continue
            M = z*w
            for d in range(8, 14):
                if not 200 <= 2**d < 3*M:
                    continue
                x = Q(2**d, 3*M)
                for D, h, c, ratio in pool:
                    cases += 1
                    loss = 2*(Q(h+2-c, 2**b+1) + Q(1, 3*2**b))
                    if x < ratio and ratio*(1-loss) <= (1+Q(1, 2**31))*x:
                        survivors.add((S, z, w, d, D))
                        hits += 1
    print("b", b, "sets per w", sizes, "trials", cases, "passes", hits)
    assert hits == len(survivors)
    return survivors


for C in range(2, 201):
    assert 2**(3*C+1) <= 2*10**C < 3*79**C < 2**(7*C+1)
    assert 3*Q(2, 3)*Q(10, 11)**C*11**C == 2*10**C
print("Cost inequalities checked for 2 through 200")

rows = [row for S in SUPPORTS for row in initial(S)]
counts = []
for b in range(2, 37):
    rows = [nxt for row in rows for nxt in grow(row, b)]
    if (b+1)%2:
        rows = [row for row in rows if passes(row, b+1)]
        count = [sum(row[0] == S for row in rows) for S in SUPPORTS]
        print("Cutoff exponent", b+1, "counts by support", count, "total", len(rows), flush=True)
        counts.append(len(rows))
        assert len(set(rows)) == len(rows)
        if b+1 in (7, 9, 11, 13):
            assert set(rows) == set().union(*(screen(S, b+1) for S in SUPPORTS))
            print("Exact match with enumeration from scratch at", b+1)
print("Paid roots with a possible index", sorted(seen))
assert not rows
assert seen == {(1627, 271, 11, 19)}
assert counts == [87, 70, 161, 137, 94, 102, 75, 70, 187, 89, 79, 43, 18, 16, 18, 4, 1, 0]


def check_compact():
    """Repeat with integer bounds, retaining just unused primes and exponents."""
    from collections import Counter
    from functools import cache
    from itertools import combinations
    from math import gcd, isqrt, prod

    TOP = 37
    SIEVE_LIMIT = isqrt(1 << TOP) + 1
    sieve = bytearray(b"\x01") * (SIEVE_LIMIT + 1)
    sieve[:2] = b"\x00\x00"
    for t in range(2, isqrt(SIEVE_LIMIT) + 1):
        if sieve[t]:
            sieve[t*t::t] = bytes((SIEVE_LIMIT - t*t)//t + 1)
    primes = [x for x in range(2, SIEVE_LIMIT + 1) if sieve[x]]


    @cache
    def factors(n):
        """Sorted distinct prime factors of n, for 1 <= n <= 2^37."""
        assert 1 <= n <= 1 << TOP
        result = []
        for a in primes:
            if a*a > n:
                break
            if n % a == 0:
                result.append(a)
                while n % a == 0:
                    n //= a
        if n > 1:
            result.append(n)
        return tuple(result)


    def prime(q):
        return q > 1 and factors(q) == (q,)


    def powerset(values):
        for k in range(len(values) + 1):
            yield from combinations(values, k)


    def new_options(B, entries, support):
        """Ordinary q in [B,2B) must satisfy q+1=2^a times used entries.

        They are odd, so their ordinary children are <B by 2*child <= q+1.
        For each odd product u there is at most one such a, namely the largest
        with 2^a*u <= 2B. Every element of entries is usable at most once.
        """
        for subset in powerset(entries):
            u = prod(subset)
            if u > B:
                continue
            a = ((2*B)//u).bit_length() - 1
            q = (u << a) - 1
            assert a >= 1 and B < q < 2*B
            if q % 3 == 1 and q not in support and prime(q):
                yield q, frozenset(subset), a


    def arrangements(options, i=0, used=frozenset(), new=(), charge=0):
        yield used, new, charge
        for at in range(i, len(options)):
            q, subset, a = options[at]
            if not used & subset:
                yield from arrangements(options, at+1, used | subset, new+(q,), charge+a)


    def root_crossings(B, entries, support, z):
        """All first crossings by the paid root, ignoring any other new vertices.

        The chosen root r is 3 mod 8 and receives z, hence r+1=4*z*u.
        Its required index p divides r-1 and satisfies 2^p=-1 mod r.
        """
        for subset in powerset(entries):
            r = 4*z*prod(subset) - 1
            if not B < r < 2*B or r % 3 != 1 or r in support or not prime(r):
                continue
            for p in factors(r-1):
                if p >= 31 and p % 6 == 1 and pow(2, p, r) == r-1:
                    yield r, p


    def first_states():
        for x in (41, 53):
            for z in (11, 17, x):
                for w in (11, 17, 19, x, 79):
                    m = 3*z*w
                    d = m.bit_length()-1
                    # The global product bound exceeds 1/2 by a margin
                    # even after division by (1+2^-31), forcing this d.
                    if 200*m*(1 << 31) <= 363*(1 << d)*((1 << 31)+1):
                        yield (x,z,w,(),w,0)


    def test(check_crossings):
        """State is (variable support prime, z, w, heads, unused w or 1, j_D)."""
        rows = list(first_states())
        crossings = []
        counts = []
        for b in range(2, TOP+1):
            B = 1 << (b-1)
            keep = []
            for x,z,w,H,u,j in rows:
                support = {11,17,19,x,79}
                entries = H + (() if u == 1 else (u,))
                assert len(entries) == len(set(entries)) and max(entries, default=0) < (1 << TOP)
                if check_crossings:
                    for r,p in root_crossings(B,entries,support,z):
                        crossings.append((p,r,x,z,w,b,H,u))
                options = list(new_options(B,entries,support))
                for used,new,extra in arrangements(options):
                    heads = tuple(sorted((set(H)-used) | set(new)))
                    v = 1 if u in used else u
                    d = (3*z*w).bit_length()-1
                    denom = 3*z*v*prod(heads)
                    power = 1 << (d+j+extra)
                    # Ratio of the hidden forest = (1+2^-p)*power/denom.
                    if power >= denom:
                        continue
                    if b % 2 == 1:
                        h = len(heads)+1+(v != 1)
                        cutoff = 2*B
                        den = 3*cutoff*(cutoff+1)
                        num = den - 2*(3*cutoff*h + cutoff+1)
                        if power*((1 << 31)+1)*den < (1 << 31)*denom*num:
                            continue
                    keep.append((x,z,w,heads,v,j+extra))
            rows = keep
            counts.append(len(rows))
            if b % 2 == 1:
                print("b", b, "rows", len(rows), "support counts",
                      [sum(t[0] == x for t in rows) for x in (41,53)],
                      "prices", sorted(Counter(t[1]*t[2] for t in rows).items()))
        assert counts[1::2] == [44,70,161,137,94,102,75,70,187,89,79,43,18,16,18,4,1,0]
        return counts, crossings


    if __name__ == "__main__":
        counts, crossings = test(True)
        assert counts[3::2] == expected[1:]
        print("First root crossings", len(crossings), sorted({t[:2] for t in crossings}))
        assert {(p,r,z,w,b) for p,r,x,z,w,b,H,u in crossings} == {(271,1627,11,19,11)}
        # Witness from FiveSuccessorTransferIndices110.exclude271. Composite
        # divisors are permitted by AsclepiasReject.asc_reject_divisor.
        v = 115417966565804897
        assert v % 3 == 2 and ((1 << 271)+1)//3 % v == 0
        assert gcd(v,2*11*17*19*41*53*79) == 1
        print("The only crossing index fails the bad-residue divisor test.")



expected = counts
check_compact()
