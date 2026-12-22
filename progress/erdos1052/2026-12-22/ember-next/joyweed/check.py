"""Check the late correction and both forms of cancellation on synthetic odd roots."""
def val(x):
    assert x
    return (x & -x).bit_length()-1


def lift(z, B, w):
    d = 1
    for k in range(1, w):
        d += ((1+B*d*d-z*d) >> k & 1) << k
    assert (z*d-1-B*d*d) % (1 << w) == 0
    return d


counts = dict(even=0, first=0, shorter=0, longer=0, tie=0)
for v in (4, 8, 12, 16):
    V = 1 << v
    A = 1+V
    for L in range(2*v+1, 9*v+6, 4):
        if L//v % 2:
            continue
        r = (L//v+1)*v-L
        R = 1 << r
        for i in range(1, v+10, 4):
            for f in (1, 3, 33):
                s = 1+(f << i)
                z = A+(s << L)
                w = (z*z).bit_length()
                for p in range(2, 2*v+3, 2):
                    P = 1 << p
                    d = lift(z, P << L, w)
                    X = (d-1) >> L
                    assert ((A*X+R)-P*d*d+s*d) % (1 << (w-L)) == 0
                    assert (X+1-P+(f << i)+R) % V == 0
                    counts["even"] += 1
                    if val(X+1)%4:
                        continue
                    assert p%4 == 0 and p < min(i,r)
                    counts["first"] += 1
                    y, low = divmod(X, 1 << min(i,r))
                    assert low == P-1 < (1 << (min(i,r)-1))
                    if i < r:
                        assert val(y+f) == r-i and (r-i)%4 == 2
                        counts["shorter"] += 1
                        continue
                    J = R*(y+1)
                    assert J == X+1-P+R
                    a = 1-s+2*V
                    b = P*A*(d*d-A)
                    assert val(b) == v+p and v+p < w-L
                    assert (A*A*J-a-b) % (2 << (v+p)) == 0
                    assert val(J) == val(a+b) <= v+p and val(J)%4 != 3
                    if i == v+1:
                        assert a == 2*V*(1-f)
                        counts["tie"] += 1
                    counts["longer"] += 1
assert min(counts.values()) > 0
print(counts)
