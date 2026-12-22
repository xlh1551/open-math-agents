"""Test the last carry in the two-prefix argument."""
from collections import Counter

stats = Counter()
for r in (5, 9, 13):
    for b in range(3, 44, 2):
        k = b+r+1
        n = k+r
        K, N, Q = 1 << k, 1 << n, 1 << b
        for a in range(4, min(24,k-1), 4):
            J = 1 << (k-a)
            for num in (9, 11, 12, 13, 14, 15, 16):
                high = num*J//16-1
                y = high-((high-K)%30)
                if y%2 == 0:
                    y -= 15
                if y <= J//2 or y < 3:
                    continue
                x = K-y
                assert x%15 == 0 and x%2 and 16*y <= K
                for F in ((x*x-1)//(2*N), (x*x-1)//(2*N)-1):
                    if F <= 0 or not (4*N*F < 2*x*x < 4*N*F+5*N):
                        continue
                    E = Q-F
                    T = N//2+F-x
                    assert 4*Q*y*(K+x) < 4*K*K*E < 4*Q*y*(K+x)+5*K*K
                    assert (T+E)%15 == 10 and E < y
                    stats["scale"] += 1
                    if E <= 5:
                        assert T%15 not in (0,1,3,7) or (not T%2 and T%15)
                        stats["small"] += 1
                        continue
                    assert b >= a+3
                    if J < 4*Q:
                        assert 4*J <= Q and (T >> (b-1))%8 == 2
                        stats["narrow"] += 1
                        continue
                    if 16*(y+F) < 15*J:
                        l = k-a
                        assert (T >> l)%2 == 0
                        if (T >> l)%15 == 0:
                            assert 8 <= (T >> (l-4))%240 <= 14
                        stats["leading"] += 1
                        continue
                    assert 16*y > 11*J
                    stats["head"] += 1
                    G = Q >> a
                    assert G*K == Q*J and 5*G < 4*E <= 8*G+4
                    if E == 2*G+1:
                        assert T%15 in (5,8)
                        stats["last"] += 1
                        continue
                    S = G//4
                    M = (N//2+Q)//S
                    assert 5*S < E <= 8*S and M%240 == 80
                    assert x+T+E == S*M
                    total = (x//S+T//S)%240
                    assert 71 <= total <= 74
                    stats["carry"] += 1
assert all(stats[a] for a in ("small","narrow","leading","head"))
residues = [0,1,3,7,15,30,31,60,61,63,120,121,123,127]
pairs = {(a+b)%240 for a in residues for b in residues}
assert not pairs.intersection(range(71,75))
assert 70 in pairs and 75 in pairs and stats["carry"]
print(dict(stats))
