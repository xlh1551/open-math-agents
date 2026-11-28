"""Reconstruct the selected minor entrywise and check its determinant over F2."""
import json
from pathlib import Path

def verify(rec):
    a,b,c,r=[rec[n] for n in ('a','b','c','r')]
    points=rec['factors']
    columns=rec['minorColumns']
    n=a*b*c
    assert len(points)==r and len(columns)==n and len(set(columns))==n
    assert all(0<=j<r*(a+b+c) for j in columns)
    # Reverse the order used by the column search. Build one row of the minor
    # per tensor entry, then eliminate earlier row pivots at the lowest set bit.
    labels={j:1<<bit for bit,j in enumerate(columns)}
    def coeff_point(h,i,j,k):
        x,y,z=points[h]
        start=h*(a+b+c)
        val=0
        if ((y>>j)&1) and ((z>>k)&1):val |= labels.get(start+i,0)
        if ((x>>i)&1) and ((z>>k)&1):val |= labels.get(start+a+j,0)
        if ((x>>i)&1) and ((y>>j)&1):val |= labels.get(start+a+b+k,0)
        return val
    seen={}
    for i in range(a):
        for j in range(b):
            for k in range(c):
                row=0
                for h in range(r): row |= coeff_point(h,i,j,k)
                while row:
                    bit=row & -row
                    if bit not in seen:
                        seen[bit]=row
                        break
                    row ^= seen[bit]
                assert row, (i,j,k,'dependent row')
    assert len(seen)==n
    return f'{a}x{b}x{c}, {r} points, {n} independent rows. Selected determinant is odd.'
if __name__=='__main__':
    import sys
    for path in sys.argv[1:]: print(verify(json.loads(Path(path).read_text())),flush=True)
