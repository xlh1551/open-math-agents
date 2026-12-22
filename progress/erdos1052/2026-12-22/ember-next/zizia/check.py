"""Check the residue tests and the identities that force their inputs."""
from itertools import product

words = [x for x in range(240)
         if all((x >> i)%15 in (0, 1, 3, 7) for i in range(5))]
assert words == [0, 1, 3, 7, 15, 30, 31, 60, 61, 63, 120, 121, 123, 127]
banned = {(10, 1), (10, 15), (4, 1), (4, 9), (2, 4)}
rows = 0
for x, y, a in product(words, words, (1, 2)):
    b = x+y+a
    assert (b%15, b%16) not in banned
    rows += 1

first = last = 0
for v in range(4, 133, 4):
    V, U = 1 << v, 1 << (v-1)
    G, J = U**3//4, 1+2*U**2-U
    assert 0 < J <= G and G%15 == 8 and J%15 == 1
    for b in range(100):
        t = U-1+2*U**2*b
        assert U*t*t+2*U**2 == 4*G+U+16*G*(b*(U-1)+U*U*b*b)
        last += 1
    for k in range(4, v, 4):
        R = 1 << k
        for u in range(v+k+1, v+k+22, 2):
            B, K = 1 << u, 1 << (u-v-k)
            G, J = B*V*R, B*V+B+1
            assert 0 < J <= G and G*K == B*B
            for c in (1, 17, 65):
                t = R*c-1
                D = (V*t+B*V*t-B-B**2)%(16*G)
                Y = (-1-V*t)%(16*G)
                assert (D+Y+J+G*K-G)%(16*G) == 0
                assert (Y//(V*R))%16 == 15
                assert (J*pow(G,-1,15)%15, (1-K)%16) in banned
                first += 1
print(rows, "pairs with carry,", first, "ordinary and", last, "resonant identities")
