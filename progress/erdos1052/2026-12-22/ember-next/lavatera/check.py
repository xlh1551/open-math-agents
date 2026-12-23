"""Check Lavatera by lifting the residues and computing d modulo 143 directly."""
from itertools import product
from math import gcd

def lifts(t, E):
    N = 2**(t-3)
    assert gcd(9*N,143) == 1
    D = (pow(2,E,143)+1)*pow(9*N,-1,143)%143
    frontier = {(0,0)}
    largest = 1
    for i in range(1,28):
        M = 1 << i
        children = set()
        for (a,b),p,q in product(frontier,(0,1),(0,1)):
            x,y = a+p*(M//2), b+q*(M//2)
            if x%min(M,8) or (x+1)*(N-y)%M != 1:
                continue
            if any((-v*pow(M,-1,15))%15 not in (0,1,3,7) for v in (x,y)):
                continue
            if gcd((M-y)*(M-1-x+D),143) == 1:
                children.add((x,y))
        frontier = children
        largest = max(largest,len(frontier))
        if not frontier:
            return i, largest
    raise ValueError((t,E,frontier))

max_depth = max_size = count = 0
for t,w in [(3,3),(7,3),(8,1),(11,3),(12,1)]:
    ends = {}
    for E in range(60):
        if E%6 == 1 and E%4 == w:
            last,size = lifts(t,E)
            max_depth, max_size = max(max_depth,last), max(max_size,size)
            count += 1
            ends[E] = last
    print("t", t, "and E mapped to first empty level", ends)
assert (count,max_depth,max_size) == (25,27,6)
print("All 25 phases excluded by depth 27, at most six pairs per phase and level")
