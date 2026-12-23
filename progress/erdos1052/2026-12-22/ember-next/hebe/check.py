"""Recompute the witnesses from scratch, and check every packed index."""
from math import lcm
from pathlib import Path
import re

for b in range(4,536,4):
    assert any(((2**b-1)*2**i+1)%p==0 for p in (11,13,29,37) for i in range(9))
for p in (29,37):
    assert {(-2**i)%p for i in range(p-1)}==set(range(1,p))

text=Path("HebeLift.lean").read_text()
rows=re.findall(r'theorem heb_(\d+) : hebCert (\d+) (\d+) (\d+) (0x[0-9a-f]+)',text)
assert len(rows)==15
steps=[(2**d+1,d,2*d) for d in (4,8,16,32,64,128,256)]
steps.extend((p,v,p-1) for p,v in [(67,6),(101,20),(131,10),(163,18),
                                (197,28),(419,22),(443,26),(523,18)])
K=1260
total=0
for (n,p,v,r,word),spec in zip(rows,steps):
    n,p,v,r=map(int,(n,p,v,r))
    assert (p,v,n)==spec and K%v==0 and v*r==n
    assert 1<p<=2**256+1 and p%2==1 and pow(2,n,p)==1
    saved=int(word,16)
    rebuilt=0
    last=0
    for x in range(r):
        for y in range(r):
            h,a=1+v*x,v*y
            L=(2**h-1)*2**a-1
            i=next((j for j in range(536) if (2**j*L+1)%p==0),None)
            if x==y==0:
                assert i is None
                continue
            assert i is not None
            index=10*(r*x+y)
            assert ((saved>>index)&1023)==i
            rebuilt|=i<<index
            total+=1
            last=max(last,i)
    assert rebuilt==saved
    K=lcm(K,n)
    print('period',n,'excluded pairs',r*r-1,'last witness',last)
assert K==68_049_921_139_200 and 2*K+14==136_099_842_278_414
print('Checked',total,'witnesses. Joint modulus',K)
