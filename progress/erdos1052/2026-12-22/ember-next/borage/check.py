"""Test the polynomial expansion and the three possible run comparisons."""
from collections import Counter

def ord2(n):
    assert n > 0
    return (n & -n).bit_length()-1

def root(B, T, w):
    # D is even. The derivative 2D+1-T is odd.
    D = 0
    for i in range(1, w):
        if ((D+1)*(D-T)+B) & (1 << i):
            D += 1 << i
    assert ((D+1)*(D-T)+B)%(1 << w) == 0
    return D

counts = Counter()
for v in range(4, 33, 4):
    V = 1 << v
    for k in range(3, v+6):
        for c in (1, 3, 5, 17, 31, 33, V+1):
            t = (1 << k)*c-1
            z = 1+V*t
            n = z.bit_length()
            w = 3*n
            S = t+V//2*t*t+(1 << (w-v+1))*15
            if k != v-1:
                assert ord2(S+1) == min(k, v-1)
            for u in range(1, n+1, 2):
                B = 1 << u
                D = root(B, V*t, w)
                r = min(w, u+2*min(u,v))
                assert (D+B+B*B-V*t-B*V*t)%(1 << r) == 0
                if u < v:
                    assert D%B == 0
                    assert ord2(D//B+1) == min(2*u, v)-u
                    assert ord2(D//B+1)%2 == 1
                    counts["lower"] += 1
                    continue
                assert D%V == 0
                X = D//V
                assert (X+(B//V)-t)%B == 0
                if k != u-v:
                    assert ord2(X+1) == min(k, u-v)
                if ord2(X+1)%4 or ord2(S+1)%4:
                    counts["run conflict"] += 1
                elif k < v-1:
                    assert k%4 == 0 and k < u-v and u+v+k+4 <= r
                    counts["first pair"] += 1
                else:
                    assert k == v-1 and u == 2*v-1 and (t+1-V//2)%V == 0
                    counts["resonance"] += 1
assert len(counts) == 4
print(dict(counts))
