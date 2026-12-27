"""Independent upper-side arithmetic for Xanthorhiza. No forest or Data assumed."""
from math import gcd, isqrt


def log2(x):
    assert x > 0
    return x.bit_length()-1


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def normalized(u, t, neg):
    assert (u % 2, t % 2) == (1, 1)
    i, k = (max(t-u, 0), max(u-t, 0)) if neg else (0,u+t)
    H, V = 1 << i, 1 << k
    F = 1 << ((i+k)//2+1)
    A = H*(1+(1 << u))+V
    assert F <= A and A+F <= H << (u+36)
    if i == 0 and k >= 2:
        assert (F-V)%8 == (-F-V)%8 == 0
    return i,k,H,V,F,A


def grades():
    pairs = tests = endpoints = 0
    for u in range(1,126,2):
        for neg in (False,True):
            for t in range(1,130 if neg else 36,2):
                i,k,H,V,F,A = normalized(u,t,neg)
                W = u+2*i
                assert W == (max(u,2*t-u) if neg else u)
                for g in range(u+76,u+130,2):
                    ell = (u+g)//2
                    assert H*(1 << (ell-2)) >= A+F
                    for a in (ell+i-4,ell+i-3,ell+i-1,ell+i):
                        assert (W+g < 2*a+8) == (ell+i <= a+3)
                        assert (W+g < 2*a+2) == (ell+i <= a)
                        tests += 1
                pairs += 1
    for b in range(0,45):
        for cost in (5,7):
            for t in range(1,220):
                lim = 219-cost*b
                for u in (0,t,lim,lim+1,max(0,2*t-lim),max(0,2*t-lim-1)):
                    if u < 0:
                        continue
                    assert (u+2*max(0,t-u)<=lim) == (u<=lim and 2*t<=lim+u)
                    if u+2*max(0,t-u)<=lim:
                        K = 101-((cost-1)//2)*b
                        assert K>=0 and b+2+u+2*max(0,t-u)<=2*K+19
                    endpoints += 1
    print("Normalized pairs",pairs,"grade comparisons",tests,"window tests",endpoints)


def checks():
    rows = clipped = phases = aligned = periods = 0
    dirs = set()
    for p in range(7,401,2):
        if not prime(p):
            continue
        for den in (1,2,6,10,14):
            L,rem = divmod(p-1,den)
            if rem or L%2 or pow(2,L,p)!=1:
                continue
            periods += 1
            for m in (1,2,3,4,7):
                for t in (1,3,5,7,17,35,65):
                    for neg in (False,True):
                        if not neg and t>35:
                            continue
                        r=m*L+(-t if neg else t)
                        e=p*r
                        if r<1 or e%6!=1 or e%5==0:
                            continue
                        N=(L//2)*(den*r+m)
                        sig=1 if pow(2,N,p)==1 else -1
                        assert pow(2,N,p)==sig%p
                        phases += 1
                        for u in (1,3,5,7,19,35,57):
                            i,k,H,V,F,A=normalized(u,t,neg)
                            assert e+u+i==2*N+k
                            U=1 << u
                            q0=(A-sig*F)*pow(H,-1,p)%p
                            q=q0+p*((1+U-q0)*pow(p,-1,8)%8)
                            q+=8*p*((U << 36)//(8*p)+1)
                            assert q>U << 36 and (q-1-U)%8==0
                            assert (pow(2,e//2,p)*(1 << ((u+3)//2))+q
                                    -1-U-pow(2,e,p)*U)%p==0
                            x=H*q+(F if sig>0 else 0)
                            y=A+(F if sig<0 else 0)
                            assert 0 < x-y < H*q
                            K=max(0,(H*q).bit_length()-log2(p)-3)
                            c,rem=divmod(x-y,p)
                            assert rem==0 and 0<c<1 << (K+3)
                            if i==0 and k>=2:
                                assert c%8==0
                                aligned += 1
                            R=1+rows%13
                            M=1 << R
                            d=1
                            for j in range(1,R):
                                if (d*d+U-d*q) & (1 << j):
                                    d+=1 << j
                            assert (d*d+U-d*q)%M==0
                            v=min(abs(u-t) if neg else u,2*R)
                            if neg:
                                hh,vv=(1,1 << v) if t<=u else (1 << v,1)
                                f=1 << ((v+3)//2)
                                qd=hh*d*d+(vv << t)
                                av=hh+(vv << t)+vv
                            else:
                                f=1 << (t//2+(v+3)//2)
                                qd=d*d+(1 << v)
                                av=1+(1 << v)+(1 << (v+t))
                            X=qd+(d*f if sig>0 else 0)
                            Y=d*(av+(f if sig<0 else 0))
                            assert (X-d*x)%M==(Y-d*y)%M==0
                            z=p%M
                            assert z and (Y+d*z*c-X)%M==0
                            rhs=z*(m*(z-1)+den*(M-t%M if neg else t))
                            assert (den*(e%M)-rhs)%M==0
                            dirs.add((den>1,neg,sig))
                            clipped+=(abs(u-t) if neg else u)>2*R
                            rows+=1
    assert len(dirs)==8
    print("Periods",periods,"phases",phases,"normalized reconstructions",rows,
          "aligned",aligned,"clipped",clipped,"directions",len(dirs))


def budgets():
    base=2**30+2**22+2**13+2**20+2**22+2**20+2**26+2**28+1
    assert base+5*2**27 < 2**31
    count=0
    for R in range(4,10001):
        for B,f in ((2*R//5,(7*R+8)//9),(3*R//5,(44*R+44)//45)):
            if R<=31+f:
                continue
            w=R//20
            assert w>=7 and B+1<=1 << (w-1)
            assert 2*R+1<=1 << (w+2) and f>=w+8
            assert B+2*w+(5*R+17)//18<=f
            total=(B+1)*(2*R+1)*8*776057*(1 << ((5*R+17)//18+B+3))
            assert 64*R<=1 << (f-1) and total<=1 << (27+f)
            count+=1
    print("Tight budgets",count,"coefficient margin",2**31-base-5*2**27)


def certificate(n,F,ell,a):
    assert F*F > n and (n-1)%F==0
    assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//ell,n)-1,n)==1


def lucas(z,X,trace):
    def mul(A,B):
        a,b,c,d=A
        x,y,w,v=B
        return ((a*x+b*w)%z,(a*y+b*v)%z,(c*x+d*w)%z,(c*y+d*v)%z)
    M=(trace,-1,1,0)
    Y=I=(1,0,0,1)
    assert (z+1)%X==0 and (X-1)**2>z
    k=(z+1)//3
    while k:
        if k&1:
            Y=mul(Y,M)
        M=mul(M,M)
        k//=2
    assert mul(Y,mul(Y,Y))==I
    assert gcd((Y[0]-1)*(Y[3]-1)-Y[1]*Y[2],z)==1


def examples():
    X=3**374
    for den,m,A,t,u in ((1,3,756172,-5,207),(2,7,3454588,-5,203),(2,7,6507,1,205)):
        L=12*A*X
        p=1+den*L
        r=m*L+t
        certificate(p,X,3,2)
        if t<0:
            z=2*m*A*X-1
            assert r==1+6*z
            lucas(z,X,12 if den==1 else 8)
            certificate(r,z,z,2)
        else:
            certificate(r,X,3,7)
        e=p*r
        a,s=log2(p),log2(e)
        b=2
        K=101-(den+1)*b
        assert e%6==1 and e%5 and p%8==1 and (e+u)%4==2
        assert p>2**590 and s>1177 and r>2*p and r%p>768
        assert pow(2,L,p)==1 and u+(3+2*den)*b<=219
        assert s+u<=2*a+2*K+19 and u-2>=abs(t)
        if t<0:
            assert r%8==3 and s+u-2*t>2*a+2*K+19
        else:
            assert r%8==5 and t<7
        for w in range(1,16,2):
            W=w+2*max(0,-t-w)
            bound=19 if w+t>=2 else 13
            assert W+4<=bound
        print("Prime pair",m,"over",den,"offset",t,"bits",a+1,log2(r)+1,"s",s,"u",u)


if __name__=="__main__":
    grades()
    checks()
    budgets()
    examples()
