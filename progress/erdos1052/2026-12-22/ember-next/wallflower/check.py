"""Enumerate full lower words before applying the prime tests."""
from functools import cache
from math import gcd, prod

@cache
def words(k):
    if k < 4:
        return ()
    if k == 4:
        return (15,)
    return (tuple(z*2 for z in words(k-1)) +
            tuple(z*16+15 for z in words(k-4)))

def passes(y, m):
    while m >= 4:
        if y & 1:
            if y & 15 != 15:
                return False
            y >>= 4
            m -= 4
        else:
            y >>= 1
            m -= 1
    return True

def count(k):
    P = prod(p for p in (11,13,19,29,37) if p<=k+10)
    shift = min(64, 2*k+8)
    cases = visited = 0
    found = []
    for high in words(k-3):
        z = high*8
        if any(gcd((z >> i)+1,P)>1 for i in range(k+1)):
            continue
        cases += 1
        a = z+1
        W = 1 << 64
        I = ((W+2-a%W)*(1+z*z)*(1+z**4)*(1+z**8)%W)*(1+z**16)%W
        assert I == pow(a,-1,W)
        l = (z & -z).bit_length()-1
        v = l | 1
        queue = [(15,4)]
        while queue:
            x,b = queue.pop()
            visited += 1
            if gcd(P,(1 << b)-x) != 1:
                continue
            M = min(shift,b+v)
            y = ((a**4+(x*x << v))*I-1) % (1 << M)
            if passes(y, M):
                if M == shift:
                    found.append((a,x,b))
                else:
                    queue.extend(((x,b+1),(x+(15 << b),b+4)))
    return cases,visited,found

rows = [count(k) for k in range(8,42,2)]
assert not any(row[2] for row in rows)
assert (sum(row[0] for row in rows),sum(row[1] for row in rows)) == (721,11723)
print("Through 40 bits:",sum(len(words(k-3)) for k in range(8,42,2)),
      "complete lower words, 721 after primes, 11723 tail nodes, 0 survivors")
c,n,f = count(42)
assert len(f)==4 and all(a == 4389455464441 for a,_,_ in f)
print("42-bit boundary:",c,"candidates,",n,"nodes,",len(f),"survivors")
