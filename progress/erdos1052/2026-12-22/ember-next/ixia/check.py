"""Check first differing bits and tie reductions on synthetic odd roots."""
def val(x):
    assert x
    return (x & -x).bit_length()-1


def lift(z, B, w):
    d = 1
    for k in range(1, w):
        d += ((1+B*d*d-z*d) >> k & 1) << k
    assert (z*d-1-B*d*d) % (1 << w) == 0
    return d


counts = dict(early=0, late=0, equal=0, shorter=0, longer=0)
for v in (4, 8, 12):
    V = 1 << v
    A = 1+V
    for L in range(v+1, 9*v+6, 4):
        for i in range(1, v+10, 4):
            for f in (1, 3, 33):
                s = 1+(f << i)
                z = A+(s << L)
                w = (z*z).bit_length()
                W = 1 << w
                for u in range(1, L+2*v+3, 2):
                    B = 1 << u
                    d = lift(z, B, w)
                    delta = A*d-1
                    assert (delta-B*d*d+(s*d << L)) % W == 0
                    k = val(delta)
                    assert 2*k < w and k%4
                    if u != L:
                        assert k == min(u, L)
                        counts["early" if u < L else "late"] += 1
                        continue
                    counts["equal"] += 1
                    assert k == L+min(i, v)
                    assert ((A-B*d)*delta+B*d*(A*s-1)) % W == 0
                    if k//v % 2:
                        continue
                    r = (k//v+1)*v-k
                    X = (d-1) >> k
                    assert delta == (A*X+(1 << r)) << k
                    assert (X+(1 << r)+((A*s-1) >> min(i,v))) % V == 0
                    if i < v:
                        assert val(X+f) == min(v-i, r)
                        assert val(X+f) % 4 in (2, 3)
                        counts["shorter"] += 1
                    else:
                        assert val(X+1) == min(i-v, r)
                        assert val(X+1) % 4 in (1, 3)
                        counts["longer"] += 1
assert min(counts.values()) > 0
print(counts)
