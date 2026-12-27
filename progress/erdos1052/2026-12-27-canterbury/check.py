"""Independent integer checks for divisor counts, cutoff selection and scaling."""
from math import isqrt


def divisors(n):
    small = [i for i in range(1, isqrt(n)+1) if n%i == 0]
    return small+[n//i for i in reversed(small) if i*i != n]


def allowed(n, ds):
    # The only prime below 19 allowed is 7, with exponent at most one.
    return n%49 != 0 and all(p not in ds for p in (2,3,5,11,13,17))


def scale(k):
    d = 1 if k < 128 else 1 << ((k.bit_length()-8)//7)
    assert 1 <= d <= 2*k and k < 4**7*d**7
    if k >= 128:
        assert 128*d**7 <= k and k+16*d**7+d <= 2*k
    return d


for L in range(1,11):
    for p in [2, 3, 5, 7, 13, 17, 19, 31, 61, 127, 257, 1031]:
        for v in range(101):
            assert (v+1)**L <= (L**L if p < 2**L else 1)*p**v
assert (4**7*15*3)**7 <= 30**28
for k in range(3,100001):
    scale(k)
for h in range(7, 2049):
    scale(1 << h)
    scale((1 << (h+1))-1)
print("Small-prime and scaling checks passed")

cases = transfers = shared = 0
for e in range(17,40001):
    ds = divisors(e)
    if not allowed(e, ds):
        continue
    cases += 1
    tau = len(ds)
    assert tau**4 <= 3*e
    for k in (3,5,10,16,127,128,16383,16384,2**21,2**35,2**63):
        d = scale(k)
        cut = 8*d+7
        if e < cut:
            c, E = e, 1
        else:
            b = min(x for x in ds if x >= cut)
            E = e//b
            p = divisors(b)[1]
            c = b//p
            shared += E%p == 0
        small = len(divisors(c))
        count = len(divisors(E))
        assert c < 15*d and small**4 <= 3*c
        assert tau <= 2*small*count
        if d*count <= 2*k:
            transfers += 1
            assert d**3*tau**4 <= 4**4*15*3*k**4
            assert tau**28 <= 30**28*k**25
assert shared > 0
print("Eligible arithmetic examples", cases, "transfers", transfers,
      "cuts with shared prime", shared)
