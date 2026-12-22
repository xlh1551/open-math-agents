"""Phases and the exact cut above the complementary low word."""
from itertools import product

phases = words = edges = 0
for j, u, h in product(range(4), (1,3), (1,5,9)):
    w = (j-2*h)%4
    q = (3*(1 << w)) % 15
    if q != (((1 << j)-1)**2+(1 << u)) % 15:
        continue
    assert j%2 and w%2
    phases += 1


def legal(y):
    return all(len(run)%4 == 0 for run in bin(y)[2:].split("0"))


for n in range(5, 21):
    N = 1 << n
    for x in range(15,N//2,30):
        if not legal(x):
            continue
        z = N-x
        for w, h in product(range(2*n-1, 2*n+10, 2), (1,5,9)):
            W = 1 << w
            if z*z > W:
                continue
            Y = 2*W*((1 << h)-1)-z
            p = w+1-n
            assert (Y >> (n-1))+2 == ((1 << h)-1) << (p+1)
            if not legal(Y):
                continue
            assert z >= 17 and z%16 == 1 and z%15 == 2*W%15
            assert n%2 == 0 and n >= 6 and p%4 == 0
            assert (Y-x)%(15*N) == 0
            assert Y%N == x and N//2 < z < N
            assert p >= n
            edges += p == n
            words += 1
assert phases and words and edges
print(phases, "phases,", words, "legal first prefixes,", edges, "precision boundaries")
