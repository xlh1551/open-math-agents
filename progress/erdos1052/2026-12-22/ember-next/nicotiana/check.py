"""Check the two rounding boundaries and the forced leading scale."""
from collections import Counter
stats = Counter()
for n in range(6,25,2):
    N = 1 << n
    for x in range(15,N//2,30):
        k = x.bit_length()
        K = 1 << k
        if 16*x < 15*K:
            continue
        z = N-x
        top = (2*z*z-1)//(4*N)
        for T in (top, top-1):
            if 2*z*z >= 4*N*T+5*N:
                continue
            stats["brackets"] += 1
            if k+1 == n:
                assert T >> (n-4) == 2
                stats["edge"] += 1
                continue
            F = T+x-N//2
            assert 4*N*F < 2*x*x < 4*N*F+5*N and F >= -1
            if F <= 0:
                assert T%15 not in (0,1,3,7) or (T%2 == 0 and T%15 != 0)
                stats["zero" if F == 0 else "minus"] += 1
                continue
            r = n-k
            cut = T >> (k-1)
            assert cut == (1 << r)-2
            if cut%15:
                continue
            b = 2*k-n-1
            assert r%4 == 1 and r >= 5 and k%2 and b > 0 and b%2
            Q = 1 << b
            assert 2*N*Q == K*K and F<Q
            stats["scale"] += 1
assert all(stats[a] for a in ["brackets","edge","zero","minus","scale"])
print(dict(stats))
