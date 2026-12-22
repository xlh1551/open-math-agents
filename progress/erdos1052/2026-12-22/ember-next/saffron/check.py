"""Finite tests of node identities and the periodic obstruction."""
from math import isqrt
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def prime(q):
    return q > 1 and all(q % t for t in range(2, isqrt(q)+1))


def oddpart(y):
    return y // (y & -y)


paths = shifts = 0
for d in range(3, 40000, 2):
    labels = {1}
    p = d
    while p > 1 and prime(p):
        labels.add(p)
        p = oddpart(p+1)
    if p != 1:
        continue
    paths += 1
    for i in range(d.bit_length()+2):
        v = ((d-1)>>i)+1
        assert oddpart(v) in labels
        shifts += 1
print(paths, "prime paths,", shifts, "rounded shifts")

periods = trials = terms = 0
for R in range(3, 76, 2):
    l = 1
    while (1<<l)%R != 1:
        l += 1
    F = ((1<<l)-1)//R
    for p in range(3, R+1, 2):
        if R%p or not prime(p) or F%p == 0:
            continue
        periods += 1
        for beta in range(-9, 10):
            if beta%p == 0:
                continue
            B = abs(beta)
            N, b = divmod(beta + R*B, R)
            assert N <= 2*B and 0 < b < R and b%p
            L = l*(p*(2*B)+1)
            # Pick the smallest valid extension to test all p blocks economically.
            j = l
            while (1<<j)-1 <= 2*B*R or ((1<<j)-1)//R%p == 0:
                j += l
            assert j <= L
            G = ((1<<j)-1)//R
            assert G%p and G > 2*B
            n = j*p
            Y = beta*pow(R, -1, 1<<n)%(1<<n)
            for y in (Y,Y+(1<<n)):
                residues = set()
                for t in range(1,p+1):
                    T = ((1<<(t*j))-1)//R
                    assert T%p == G*t%p
                    A = ((y>>(t*j))+1)<<(t*j)
                    assert A+N == y+B+b*T
                    residues.add(A%p)
                    terms += 1
                assert residues == set(range(p))
                assert any(((y>>(t*j))+1)%p == 0 for t in range(1,p+1))
                trials += 1
print(periods, "periods,", trials, "signed trials,", terms, "blocks")
