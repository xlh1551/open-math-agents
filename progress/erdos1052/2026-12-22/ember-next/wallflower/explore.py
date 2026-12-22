"""Exploration above 40 bits. The Lean endpoint uses 64 bits of precision."""
from math import prod, gcd
from check import passes, words

def experiment(k, limit):
    P = prod(r for r in (11,13,19,29,37) if r<=k+10)
    candidates = nodes = survivors = 0
    for high in words(k-3):
        z = high*8
        if any(gcd((z >> i)+1,P)>1 for i in range(k+1)):
            continue
        candidates += 1
        a = z+1
        I = pow(a,-1,1 << limit)
        v = ((z & -z).bit_length()-1) | 1
        queue = [(15,4)]
        while queue:
            x,b = queue.pop()
            nodes += 1
            if gcd(P,(1 << b)-x)!=1:
                continue
            M = min(limit,b+v)
            y = (a**3-1+((I*x*x)<<v)) % (1<<M)
            if passes(y,M):
                if M==limit:
                    survivors += 1
                else:
                    queue.extend(((x,b+1),(x+(15 << b),b+4)))
    return candidates, nodes, survivors

if __name__ == '__main__':
    for k, last in zip(range(42,51,2), (69,49,49,71,62)):
        c,n,s = experiment(k,2*k+8)
        assert s==0 and experiment(k,last)[2]==0
        assert experiment(k,last-1)[2]>0
        print(k,c,n,"survivors at precisions 64 and 2k+8:",experiment(k,64)[2],s)
