"""Regenerate small binary windows and the geometric suffix identity."""
from math import gcd
def words(bits):
    if bits == 0:
        yield 0
        return
    for x in words(bits-1):
        yield 2*x
    if bits >= 4:
        for x in words(bits-4):
            yield 16*x+15

states = periods = windows = shared = many = 0
for w in range(3, 28):
    M = 2**w
    for x in words(w-3):
        d = 8*x+1
        inv = -pow(d,-1,M)
        for A in (1,3,5,7,9,21,23,45,65,127,513):
            Q = (A*inv) % M
            if Q < 2*A:
                Q += ((2*A-Q+M-1)//M)*M
            assert Q >= 2*A and (Q*d+A)%M == 0
            states += 1
            shared += gcd(A,Q) > 1
            for r in range(1, w-1):
                assert A*((1 << r)-1)%Q
                periods += 1
            m = Q.bit_length()
            seen = set()
            for i in range(1,w-m+1):
                a = d%(2**i)
                z, rem = divmod(Q*a+A,2**i)
                y = (d-1)//(2**i) % (2**m)
                assert a < 2**i and rem == 0 and 0 < z <= Q and (Q*y+z)%(2**m) == 0
                assert y not in seen
                seen.add(y)
                windows += 1
            many += len(seen) >= 2
assert many > 0 and shared > 0
print(states, "inverses,", shared, "with shared factors,", periods, "period tests,", windows, "windows,", many, "multi-window cases")
suffixes = 0
for p in range(1, 10):
    A = (1 << p)-1
    for v in range(1, 13):
        G = sum(1 << (p*i) for i in range(v))
        assert A*G+1 == 1 << (p*v)
        for b in range(1, 8):
            for y in range(1, 1 << p):
                for x in (1, (1 << b)-1):
                    e = x + (y << b)*G
                    c = A*x-(y << b)
                    assert A*e == (y << (p*v+b))+c
                    suffixes += 1
print(suffixes, "geometric suffixes checked")

tests = exact = 0
for u in range(39, 90, 2):
    B = 1 << u
    V = 1 << ((u+3)//2)
    assert 254*((B//256)-1+V+8)<B
    for A in range(3,128,2):
        for a in range(u-12,u+3):
            for k in range(2,5*A,4):
                tests += 1
                delta = abs(A*B-k*(1 << a))
                if 2*delta < B:
                    assert delta == 0 and k == 2*A and u == a+1
                    exact += 1
assert exact == 26*63
print(tests, "fractional candidate tests,", exact, "exact alignments")
