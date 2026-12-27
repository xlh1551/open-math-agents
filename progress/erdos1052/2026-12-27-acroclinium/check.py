"""Independent arithmetic checks for Acroclinium. No admissible Data is asserted."""
from math import gcd, isqrt


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def seq(m,j,w,l):
    a,b=2,w
    for _ in range(m):
        a,b=b,w*b+j*l*a
    return a


def norm(m,D,j,w,l):
    return j**m-D*seq(m,j,w,l)+D*D*(-l)**m


def basecase():
    low=up=0
    for m in range(3,22,2):
        for j in range(1,14):
            for w in range(0,19):
                c=j-w
                assert seq(m,j,w,c)==j**m+(w-j)**m
                assert norm(m,1,j,w,c)==0
                for z in range(-14,15):
                    l=c+(m-1)*z
                    y=norm(m,1,j,w,l)
                    if w%2==0 and j%2 and z:
                        assert y%(l-c)==0 and (y//(l-c))%2==1
                        assert (seq(m,j,w,l)-seq(m,j,w,c))%(2*(l-c))==0
                        assert y
                        low+=1
                    if 0<=w<=j and z>0:
                        assert seq(m,j,w,l)>=seq(m,j,w,c)
                        assert y<0
                        up+=1
    print('Offset one',low,'odd slopes',up,'upper comparisons')


def records():
    pairs=hits=big=small=large=0
    cases=set()
    for p in range(7,1800,2):
        if not prime(p):
            continue
        for m in range(3,18,2):
            for k in range(0,10):
                t=2*k+1
                r=m*(p-1)+t
                e=p*r
                if not prime(r) or e%6!=1 or e%5==0:
                    continue
                D=1<<k
                x=pow(2,e//2,e)
                assert e//2==(p//2)*(r+m)+k
                assert (e//2)*m+k==(r//2)*(m*p+1)
                assert x%p==D%p and (D*pow(x,m,r))%r==1
                pairs+=1
                for u in range(1,32,2):
                    B,H=1<<u,1<<((u+1)//2)
                    for C in (1,B):
                        q=(1+B+2*C*x*x-2*H*x)%e
                        q+=e*((1+B-q)*pow(e,-1,8)%8)
                        z,rem=divmod(q+2*H*D-1-B-2*C*D*D,2*p)
                        assert rem==0
                        J,W,L=m*C,m*H,m*(C*D*D-H*D)+(m-t)*z
                        assert (J*x*x-W*x-L)%r==0
                        y=norm(m,D,J,W,L)
                        assert y%r==0
                        if C==1:
                            assert y
                            if k==0:
                                assert z%2==1
                        if C==B and u>=7:
                            c=min(2+((abs(m-t)&-abs(m-t)).bit_length()-1),(u-1)//2)
                            assert z%4==0 and (J|W|L)%(1<<c)==0
                            assert y%(r<<(c*m))==0
                            big+=1
                        if 2*D*D*H<=p and 16*q*q<B*e:
                            Z=isqrt(m//8)+1
                            assert -H<=2*z<=m*H and 2*abs(z)<=Z*H
                            R=m*max(C*D*D,H*D)+abs(m-t)//2*Z*H
                            assert max(J,W,abs(L))<=R
                            assert abs(y)<=(1+2*D*2**m+D*D)*R**m
                            if C==B and k>=1:
                                assert L>=J and y<0
                            if C==B and k==0 and q>=4*B:
                                assert y<0
                            small+=1
                        if C==B and k==0 and q>=4*B:
                            assert y<0
                            large+=1
                        cases.add((C==B,t==1,t>m))
                        hits+=1
    assert len(cases)==6
    print('Prime pairs',pairs,'synthetic records',hits,'high',big,'small fits',small,
          'offset-one separated upper',large,'ranges',len(cases))


def coefficients():
    count=lo=hi=0
    for m in range(3,42,2):
        Z=isqrt(m//8)+1
        for k in range(1,25):
            t=2*k+1
            D=1<<k
            assert t<=D**2
            for u in range(1,36,2):
                B,H=1<<u,1<<((u+1)//2)
                for z in (-H//2,0,Z*H//2):
                    J,W,L=m*B,m*H,m*(B*D*D-H*D)+(m-t)*z
                    assert J<=L
                    y=norm(m,D,J,W,L)
                    assert y<0
                    R=m*B*D*D+abs(m-t)//2*Z*H
                    assert abs(y)<=(1+2*D*2**m+D*D)*R**m
                    count+=1
                    lo+=t<m
                    hi+=t>m
    print('Upper bounds',count,'t smaller',lo,'t larger',hi)


def certificate(n,X,ell,a):
    assert X*X>n and (n-1)%X==0
    assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//ell,n)-1,n)==1


def examples():
    for m,t,A in ((3,1,2517907),(5,3,2146864)):
        if m==3:
            X=3**374
            p=1+12*A*X
            r=3*p-2
            certificate(p,X,3,3)
            certificate(r,X,3,3)
        else:
            X=7**215
            p=1+4*A*X
            r=5*p-2
            z=(r-1)//2
            certificate(p,X,7,2)
            certificate(z,X,7,3)
            certificate(r,z,z,2)
        assert (p*r)%6==1 and (p*r)%5
        a=r.bit_length()-1
        D=1<<((t-1)//2)
        F=1+D*D+2*D*2**m
        ends=[]
        for up in (False,True):
            coef=m*(D*D if up else D)+abs(m-t)//2
            bits=(F*coef**m).bit_length()
            fit=[]
            for u in range(1,501,2):
                B,H=1<<u,1<<((u+1)//2)
                c=3 if up and u>=7 else 0
                v=u if up else (u+1)//2
                if m*v+bits<=a+m*c:
                    C=B if up else 1
                    R=m*max(C*D*D,H*D)+abs(m-t)//2*H
                    assert F*R**m<r<<(m*c)
                    assert 2*D*D*H<=p
                    fit.append(u)
            assert fit==list(range(1,max(fit)+1,2))
            ends.append(max(fit))
        assert ends==([403,205] if m==3 else [239,121])
        print('Prime pair',m,t,'log r',a,'odd widths',*ends)


if __name__=='__main__':
    basecase()
    records()
    coefficients()
    examples()
