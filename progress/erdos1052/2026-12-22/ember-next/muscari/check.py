"""Direct rational descents and exhaustive terminal inequalities."""
from fractions import Fraction
from random import Random

rng=Random(240990)
steps=0
for _ in range(1200):
    g=rng.randrange(3,15,2)
    u=rng.randrange(2*g+1,8*g,2)
    k=(u+g)//2
    B=2**u
    K=2**k
    q=rng.randrange(K-1,K//2-1,-1)
    if q*q<=4*B:
        q=K-1
    assert q*q>4*B
    n=rng.randrange(4,42)
    initial=2**(u*n)
    x,y=Fraction(initial),Fraction(-1)
    for i in range(n):
        z=(q*x-y)/B
        assert z>0 and B*z<=K*x and K*z<=2**g*x
        if i:
            assert 2**g*B*z<=(2**g-1)*K*x
            assert B*z<=q*x
        x,y=z,x
        steps+=1
    for P,Q in [(K,q),(2**g,2**g-1)]:
        assert x*B**n*P**(n-1)<=initial*K**n*Q**(n-1)
print('rational steps',steps)

stats=[0,0,0,0]
for g in range(3,18,2):
    for u in range(2*g+1,125,2):
        for w in range(u):
            m=min(w,u-w)
            for n in range(1,19):
                e=2*(n*u+w)+u
                J=(2*n+1+2*(m!=w))*g
                F=J+2*(n+1)*g
                # Test the greatest r satisfying the three terminal inequalities.
                r=min(((n+1)*g-m-1)//2,(2*m+J-u-4)//4)
                if m>=3 and 3*m+3<=u:
                    r=min(r,(F-u-2*m-1)//8)
                if r<0:continue
                assert 2*u*u+12*u*r<(3*e+u)*g
                stats[2*(m!=w)+(3*m+3<=u)]+=1
assert min(stats)>0
print('feasible terminal cases',stats)
