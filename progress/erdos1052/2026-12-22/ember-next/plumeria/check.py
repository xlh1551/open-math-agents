"""Evaluate the four periods directly. Records the first obstruction per residue."""
from math import lcm
period=1
for p,t,r,b in ((11,10,2,6),(13,12,4,4),(19,18,2,15),(29,28,4,21)):
    assert pow(2,t,p)==1
    first={}
    for x in range(1,t,r):
        hit=next((i for i in range(t) if (2**i*(2**x-2)+1)%p==0),None)
        if x==1:
            assert hit is None
        else:
            assert hit is not None and hit<=b
            first[x]=hit
    assert max(first.values())==b
    print('mod',p,first)
    period=lcm(period,t)
assert period==1260
for h in range(1,1261,4):
    if h%12!=1:
        assert any((pow(2,i,13)*(pow(2,h,13)-2)+1)%13==0 for i in range(5))
    if h>1:
        assert any((pow(2,i,p)*(pow(2,h,p)-2)+1)%p==0
                   for p in (11,13,19,29) for i in range(22))
print('period',period)
