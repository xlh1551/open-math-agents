"""Test endpoint selection and the two alternatives on finite integer sets."""
from random import Random

rng=Random(1052)
total=0
for r in range(1,24):
    for _ in range(150):
        R=rng.randint(1,25)
        edges=[]
        P=set()
        for i in range(r):
            d=R*4**i
            a=rng.randint(0,4*d)
            b=a+rng.randrange(d,3*d)
            edges.append((a,b))
            P.update((a,b))
        taken=set()
        for i,(a,b) in enumerate(edges):
            choices=[z for z in P if a<=z<b and all(z<x or z>=y for x,y in edges[:i])]
            assert choices and not taken.intersection(choices)
            taken.add(min(choices))
            total+=1
        assert len(taken)==r<=len(P)
first=second=0
for _ in range(50000):
    H=rng.randint(200,500)
    U=rng.randrange(1,H)
    T=rng.randrange(1,H//3+1)
    S={H}|{rng.randrange(1,2*H) for _ in range(9)}
    S={x for x in S if x<=H-U or x>=H}
    pool={x for x in S if H<=2*x and x<7*H}
    pool|={H-x for x in S if U<=x<H}
    for x in S:
        if H+T<=x<H+3*T:
            assert x in pool and H in pool
            first+=1
        for y in S:
            if x<H and y<H and H+T<=x+y<H+3*T:
                assert H-min(x,y) in pool and max(x,y) in pool and T<=x-(H-y)<3*T
                second+=1
print(total,first,second)
cases=0
for _ in range(3000):
    R=rng.randint(1,50)
    n=rng.randrange(1,20)
    J=rng.randrange(1,15)
    S={rng.randint(0,7*R*4**rng.randrange(n)) for _ in range(100)}
    C=[0]+[sum(x<7*R*4**k for x in S) for k in range(n)]
    for d in [J,2]:
        prev=0
        for k in range(n):
            bank=sum(C[max(0,k+1-i)] for i in range(d))
            assert bank+C[max(0,k+1-d)]==prev+C[k+1]
            prev=bank
            cases+=1
print('moving sums',cases)
