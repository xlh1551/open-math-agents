from itertools import product
if not __debug__: raise SystemExit('Assertions required')
R = {0,1,3,7}
P = (7,11,13,31,41)
S = {p:{x*x%p for x in range(p)} for p in P}
def high(h,k,x):
    return all((2**(h+k)-x)%p for p in P)
def suffix(n,r):
    return (n%8==0 or (n%8 in (1,5,7) and r==0)
            or (n%8 in (2,6) and r==1) or (n%8==4 and r==3))
def clear(N,D):
    V={0}
    for i in range(1,83):
        M=2**i
        V={a for z in V for a in ([z] if i<=3 else [z,z+M//2])
           if (b:=(N-pow(1+a,-1,M))%M)>=0
           and all((-v*pow(M,-1,15))%15 in R for v in (a,b))
           and (M-b)%11 and (M-b)%13 and (M-1-a+D)%11}
        if not V:return i
    raise AssertionError((N,D))
for t,w in product(range(15,18),(1,3)):
    Q=list(product(range(1,60,4),range(4,8),range(4)))
    hits=set()
    for k in range(2,74):
        L=[]
        for h,p,n in Q:
            if (2**(k+1)-p-1)%15 not in R or not high(h,k,p):continue
            if not p*p<2**(k+2)*(n+1) or not 2**(k+2)*n<(p+1)**2:continue
            if k+1>=t:
                r=(n+2**(k+1-t)*(2**t-2**w-1))%15
                if r not in R or k+1==t and not suffix(n,r):continue
            if k==t+6 and p==2**k:continue
            if k==t+10 and n%2048==0:
                N=n//2048
                assert N in {15376,30752,25088,50176,65041}
                hits.add(N)
                continue
            if (k>=t and (k+t-1)%4==w and (4*h+k+t)%6==0 and n%2==0
                and (k<t+2 or n%8==0) and all(((n+1)**2+2**(k+2*h)*(n+1)
                -2**(k+3-t))%v in S[v] for v in P)):
                raise AssertionError(('endpoint',t,w,h,k,p,n))
            L.extend((h,2*p+i,2*n+j) for i,j in product(range(2),repeat=2))
        Q=L
        if not Q:break
    assert not Q
    print(t,w,k,{N:max(clear(N,D) for D in range(11)) for N in hits})
