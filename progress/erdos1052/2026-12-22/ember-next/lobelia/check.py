from random import Random
rng=Random(19763)
stats=[0,0,0]
for _ in range(20000):
    u=rng.randrange(11,10000,2)
    n=rng.randrange(3,241)
    w=rng.randrange((u+3)//4,(3*u)//4+1)
    j=n*u+w
    X=pow(2,j,15)-1
    Y=-1
    q=1+pow(2,u,15)*X**2
    factor=pow(2,-u,15)
    for i in range(n):
        X,Y=((q*X-Y)*factor)%15,X
    z=((q*X-Y)*pow(2,-w,15))%15
    right=(w>u-w)
    m=min(w,u-w)
    a,b=(z,X) if right else (X,z)
    T=((1+a*b)*pow(2,-m,15))%15
    stats[0]+=1
    if T*a*a%15!=1:continue
    stats[1]+=1
    assert right and j%4==3 and n%6==5
    assert (m%4,T) in ((3,4),(1,1))
    if u<=3*m+2:
        assert 2*w>u and 3*w<=2*u+2
        stats[2]+=1
print(stats)
