"""Check central scale endpoints and the two square congruences."""
from random import Random
rng = Random(197)
for _ in range(40000):
    s = rng.randrange(19,1025)
    g = rng.randrange(3,s-11)
    l = rng.randrange((45*s+6)//7+1,80*s)
    for m in (max((3*l-g)//2,(45*s-l)//2)+1,3*l-3):
        u = 2*m+l
        assert 4*l<u+g and 45*s<u
        V = (u+2*l)//3
        assert m<V
        A = (2*V+g-l)//4
        i = min(2*l,m)
        assert max(A,l)+s+4<=i
        assert (3*(1<<s))*(1<<A)+(1<<(s+l)) < 1<<i
    t = rng.randrange(1,48)
    Z = 1<<t
    a = Z*rng.randrange(1,100)+rng.choice((-1,1))
    b = Z*rng.randrange(1,100)+rng.choice((-1,1))
    assert (Z*a*a+b*b)%(2*Z)==Z+1
print("central scale endpoints 80000, norm residue trials 40000")
