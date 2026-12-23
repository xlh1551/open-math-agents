from itertools import product
if not __debug__: raise SystemExit('Assertions required')
R = {0,1,3,7}
P = (7,11,13,31,41)
S = {p:{x*x%p for x in range(p)} for p in P+(17,61,331)}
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
centres=set()
special=set()
for h in [1,13,17,29,37,41,49,53]:
    Q=list(range(4,8))
    C=0
    lasts=[]
    for k in range(2,24):
        C+=len(Q)
        Q=[p for p in Q if (2**(k+1)-p-1)%15 in R and high(h,k,p)]
        if k>=17:
            t=k+1
            for w in (1,3):
                X=[(p,p*p//2**(k+2)+i) for p in Q for i in (0,1)]
                for j in range(k,k+96):
                    C+=len(X)
                    L=[]
                    for p,n in X:
                        if (2**(j+1)-p-1)%15 not in R or not high(h,j,p):continue
                        if not p*p<2**(j+2)*(n+1) or not 2**(j+2)*n<(p+1)**2:continue
                        if j+1>=t:
                            r=(n+2**(j+1-t)*(2**t-2**w-1))%15
                            if r not in R or j+1==t and not suffix(n,r):continue
                        if j==t+6 and p==2**j:continue
                        if j==t+10 and n%2048==0:
                            N=n//2048
                            if N==261121:
                                assert (t,w,h%12)==(19,3,1)
                                special.add((t,w,h%12))
                                continue
                            centres.add(N)
                            continue
                        if (j>=t and (j+t-1)%4==w and (4*h+j+t)%6==0 and n%2==0
                            and (j<t+2 or n%8==0) and all(((n+1)**2+2**(j+2*h)*(n+1)
                            -2**(j+3-t))%v in S[v] for v in P+(17,61,331))):
                            raise AssertionError(('endpoint',t,w,h,j,p,n))
                        L.extend((2*p+i,2*n+b) for i,b in product(range(2),repeat=2))

                    X=L
                    if not X: break
                assert not X,(h,t,w,j)
                lasts.append(j)
        Q=[2*p+i for p in Q for i in (0,1)]
    print(h,C,lasts)
assert special=={(19,3,1)}
assert (2**19+261121)%13==1
assert (2**7+1)%13==12
assert all(((d-1)//2+1)%13==0 for d in range(1,105) if d%8==1 and d%13==12)
assert sorted(centres)==[73441,143648,152881,203401,231361,246016,287296,301088,401408,492032,516128,602176,802816,1032256,1048600,1175056,1223255,2298368,2350112,2446096,3254416,3701776,3936256,4177936,4817408,4892192,6422528,6508832,7403552,7872512,7900313,8258048,8355872,8384513]
print({N:max(clear(N,D) for D in range(11)) for N in sorted(centres)})
