def p(n): return pow(2,n,15)
import re
from pathlib import Path
codes={(int(j),int(u)):int(c) for j,u,c in re.findall(r'^  \| (\d), (\d) => (\d+)$',Path(__file__).with_name('KalanchoeTable.lean').read_text(),re.M)}
assert len(codes)==8
survivors=[]
for j in range(4):
    for u in [1,3]:
        X,Y=(p(j)-1)%15,14
        q=(1+p(u)*X*X)%15
        x0,y0=X,Y
        for n in range(24):
            assert (codes[j,u]>>(8*n))%256==X*16+Y
            w=(j-n*u)%4
            z=(q*X-Y)*p(-w)%15
            for right in [0,1]:
                a,b,m=(z,X,u-w) if right else (X,z,w)
                T=(1+a*b)*p(-m)%15
                if T*a*a%15==1:
                    survivors.append((j,u,n,right,m%4,T))
                    assert right==1 and j==3 and n%6==5
            X,Y=(q*X-Y)*p(-u)%15,X
        assert (X,Y)==(x0,y0)
assert len(survivors)==8
print(survivors)
