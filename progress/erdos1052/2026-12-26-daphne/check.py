#!/usr/bin/env python3
"""Independent finite word tests and direct integer square interval samples."""
from itertools import product

DIGITS = {0, 1, 3, 7}


def check(test, witness):
    if not test:
        raise AssertionError(witness)


def paired():
    states = {(0, 0)}
    for i in range(1, 5):
        states = {(b, v) for x, y in states
                  for b, v in product((2*x, 2*x+1), (2*y, 2*y+1))
                  if b-v in (0, 1) and b % 15 in DIGITS
                  and (2**(i+1)-v-1) % 15 in DIGITS}
        print("Paired states at", i, sorted(states))
    check(states and all(b < 2 for b, v in states), states)
    sums = {(x+y) % 15 for x, y in product(DIGITS, repeat=2)}
    check(sums.isdisjoint({7+4, 7+5}), sums)
    print("Possible digit sums modulo 15", sorted(sums))


def endpoint():
    # The endpoint index i is 3 modulo 4. Subtracting 3a+2 from
    # m = 1 modulo 4 leaves no index a or a+1 in the short case.
    check(all((a+j) % 4 != 3 for a in range(0, 16, 4) for j in (0, 1)), "short index")
    # At i=3 modulo 4 the low digit forces v=0 modulo 15.
    for i in (3, 7, 11):
        vs = {v for v in range(15) if (1+v-2**(i+1)) % 15 == 0}
        check(vs == {0}, (i, vs))
    # v+1 is divisible by 2^24. The even option b=v+1 would have
    # residue 1 modulo 15, whereas an even b must be 0 modulo 15.
    ds = {diff for v in range(30) for diff in (0, 1)
          if v % 15 == 0 and (v+1) % 2 == 0
          and ((v+diff) % 2 or (v+diff) % 15 == 0)}
    check(ds == {0}, ds)
    # Equality propagates backwards. Enumerate all seven-bit words
    # beginning with the first one, in every starting phase.
    counts = []
    for k in range(1, 8):
        count = 0
        for start, word in product(range(12), range(2**(k-1), 2**k)):
            for r in range(1, k+1):
                b = word >> (k-r)
                L = 2**(1+start+r)
                if not (b % 15 in DIGITS and (L-b-1) % 15 in DIGITS
                        and (b+1) % 31 and (L-b) % 7 and (7*L-b) % 13):
                    break
            else:
                count += 1
        counts.append(count)
    check(counts == [1]*6+[0], counts)
    check(all((b+1) % 2**24 for b in range(64)), "suffix")
    print("First-one words through length seven", counts)


def squares():
    tested = 0
    for a in (2, 3, 4, 8, 12, 16, 60, 1260, 2520):
        A = 2**a
        T, U = A*(2*A*A+2*A-1)+1, A*(A*A+2*A)
        C = 4*A**3
        F, G = T*T-C*U, 2*T-C
        check((F, G) == (5*A*A-2*A+1, 4*A*A-2*A+2), a)
        check(0 < G <= F and (A//2)*F <= C, a)
        check(4*C <= 4*A*F-(A//2)*G and 4*A*F <= 5*C, a)
        if a % 1260 == 0:
            check(all(T % p == 4 for p in (15, 31)), a)
        for i in sorted({*range(min(a, 14)), a-1, a+2}):
            P = 2**i
            end = P if i < a else P//8
            choices = range(end) if end <= 8192 and a <= 60 else {0, end//2, end-1}
            for b in choices:
                p = P*T-b-1
                # Enumerate the full interval of n allowed by the two squares.
                lo = p*p//(C*P)
                hi = ((p+1)**2-1)//(C*P)
                check(lo <= hi <= lo+2, (a, i))
                for n in range(lo, hi+1):
                    v = P*U-n-1
                    if 0 <= v < P:
                        check(b-v in ((0, 1) if i < a else (4, 5)), (a, i, b, v))
                        tested += 1
    print(tested, "admissible square interval samples checked")


if __name__ == "__main__":
    paired()
    endpoint()
    squares()
