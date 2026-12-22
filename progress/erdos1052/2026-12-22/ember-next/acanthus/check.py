"""Compare the signed expansion against direct bit comparisons."""
from collections import Counter
stats=Counter()
for L in range(1,11):
    m=1<<L
    for x in range(m):
        for p in range(1,L+1):
            W=(1<<p)-1
            lo=x%(1<<p)
            bits=[(x>>i)&1 for i in range(L)]
            c=[0]*p+[bits[i-p]-bits[i] for i in range(p,L)]
            value=sum(a<<i for i,a in enumerate(c))
            mismatches=[i for i in range(L-p) if bits[i]!=bits[i+p]]
            assert [i for i,a in enumerate(c) if a]==[i+p for i in mismatches]
            assert (W*x+lo-value)%m==0
            for u in (0,1):
                D=m-x-u
                assert abs(lo-W*u)<1<<p
                assert (W*D-(lo-W*u-value))%m==0
                stats['complement']+=1
            stats['direct']+=1
            if p==1:
                assert len(mismatches)==((x^(x>>1))%(1<<(L-1))).bit_count()
                stats['changes']+=1
print(dict(stats))
