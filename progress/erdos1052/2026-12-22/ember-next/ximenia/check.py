"""Test divisibility across protected cuts and the ordered cross-term sum."""
from itertools import combinations,product
from collections import Counter
stats=Counter()
for n in range(1,7):
    for word in product([-1,0,1],repeat=n):
        f={i:c*2**i for i,c in enumerate(word) if c}
        for x in range(1,2*n):
            for y in range(x+1,2*n+1):
                pairs={(i,j) for i in f for j in f if x<=i+j<y}
                if not pairs or any(x<=i<y for i in f):
                    continue
                B={i for i,j in pairs if i>j}
                E={j for i,j in pairs if i>j}
                if B&E or pairs!=set(product(B,E))|set(product(E,B)):
                    continue
                assert sum(f[i]*f[j] for i,j in pairs)==2*sum(f[i] for i in B)*sum(f[i] for i in E)
                stats['cross']+=1
for k in range(4,13):
    for places in product([0,k-3,k,k+1],repeat=3):
        for coeff in product(range(-2,3),repeat=3):
            terms=[a<<p for a,p in zip(coeff,places)]
            if sum(terms)%(1<<k):
                continue
            assert sum(t for p,t in zip(places,terms) if p<k)==0
            stats['low']+=1
print(dict(stats))
