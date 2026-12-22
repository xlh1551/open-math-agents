"""Independent tests of the family in FAMILY.md, across 101 parameter values."""
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Enable assertions")

for n in range(101):
    v = 25+30*n
    e = 3*v
    U = 2**v+1
    Q = 2**(2*v)-2**v+1
    labels = {}
    def add(c,*kids):
        x = 2**c
        assert c>0
        for y in kids:
            assert y in labels
            x *= y
        x -= 1
        assert x > 1 and x%3==1 and x not in labels
        labels[x] = (c,kids)
        return x
    x = add(7)
    for c in [1]*3+[3,1,1,1]*(2+5*n):
        x = add(c,x)
    assert x*21 == 331*2**(v-7)+5
    d = add(1,add(3),x)
    for c in [1,3,1,1]:
        d = add(c,d)
    kids = [y for _,a in labels.values() for y in a]
    assert len(kids)==len(set(kids)) and set(labels)-set(kids)=={d}
    assert sum(c for c,_ in labels.values())==v+7 and min(labels)==7 and labels[7][0]==3
    assert 3*d==331*U and d>331 and d%331==0
    assert Q*U==2**e+1 and Q%331==0 and gcd(U,Q)==3 and U%9!=0
    D = 3*(Q//331)
    assert d*D == 2**e+1 and U//gcd(U,D)==U//3
    assert (3*d)%U==0 and d%U!=0 and D%U!=0 and 16*2**2<=e
    if n>=2:
        assert U//3 > max(e**8, 2**isqrt(e//16))
    if n==2:
        print("Least factor 3, e, d, minimum positive-side multiplier",e,d,U//3)
print("Checked paths with a second leaf",n+1)
