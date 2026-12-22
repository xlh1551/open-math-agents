"""Check both early cases and the two cancellation identities on synthetic odd roots."""
def val(x):
    assert x
    return (x & -x).bit_length()-1


def lift(z, B, w):
    d = 1
    for k in range(1, w):
        d += ((1+B*d*d-z*d) >> k & 1) << k
    assert (z*d-1-B*d*d) % (1 << w) == 0
    return d


counts = dict(early=0, low=0, low_ties=0, high=0, high_ties=0)
for v in (4, 8, 12):
    V = 1 << v
    A = 1+V
    for L in range(v+1, 9*v+6, 4):
        for i in range(1, v+10, 4):
            for f in (1, 3, 33):
                s = 1+(f << i)
                z = A+(s << L)
                w = (z*z).bit_length()
                for u in range(1, L, 2):
                    if u//v % 2:
                        continue
                    counts["early"] += 1
                    B = 1 << u
                    d = lift(z, B, w)
                    delta = A*d-1
                    X = (d-1) >> u
                    r = (u//v+1)*v-u
                    t = L-u
                    T = 1 << t
                    M = 1 << (w-u)
                    assert (A*X+(1 << r)-d*d+T*s*d) % M == 0
                    if r > 1:
                        assert X%4 == 1
                        continue
                    assert t%4 == 2 and u%4 == 3
                    if u < v:
                        counts["low"] += 1
                        c = 1-B*B*(X-1)+T*s*B
                        a = B*B-T*s*(1-B)
                        assert c%2 and (c*(X+1)-a)%M == 0
                        assert val(X+1) == val(a) < w-u and val(a)%4 != 0
                        if t == 2*u:
                            counts["low_ties"] += 1
                            assert val(a) == t+min(i,u)
                        continue
                    counts["high"] += 1
                    assert u+1 >= 3*v and (u+1)//v%2 and u+1 != 4*v
                    assert val(X+1) == min(t,v)
                    a = delta*(A*d+1)
                    b = (A*A-1)**2
                    c = T*s*A*A*d
                    assert (A**3*(X+1+V)-a-b+c)%M == 0
                    if t == 2*v+2:
                        counts["high_ties"] += 1
                        assert b-c == V**4-T*A*(s-1)-T*s*A*delta
                        assert val(a+b-c) == min(u+1,4*v,t+i)
                    else:
                        assert val(a+b-c) == min(t,2*v+2)
                    assert val(X+1+V) == val(a+b-c) < w-u
                    assert val(X+1+V)%4 != 1
assert min(counts.values()) > 0
print(counts)
