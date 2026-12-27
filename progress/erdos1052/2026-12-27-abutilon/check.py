"""Independent arithmetic checks for Abutilon. No admissible Data is asserted."""
from math import isqrt


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def seq(m,j,w,l):
    a,b=2,w
    for _ in range(m):
        a,b=b,w*b+j*l*a
    return a


def norm(m,D,j,w,l):
    return D*D*j**m-D*seq(m,j,w,l)+(-l)**m


def descent():
    n=zeros=0
    for k in range(1,7):
        D=1<<k
        for m in range(3,16,2):
            for j in range(-4,5):
                for w in range(-4,5):
                    for l in range(-4,5):
                        y=norm(m,D,j,w,l)
                        assert norm(m,D,2*j,2*w,2*l)==y<<m
                        if not ((w|l)%2):
                            assert seq(m,j,w,l)%(1<<((m+1)//2))==0
                        if m>2*k:
                            assert y or not (j or w or l)
                            assert y%(2*D*D) or not ((j|w|l)%2)
                        if y==0:
                            for a in range(1,2*k+1):
                                assert j%(1<<a) or w%(1<<a) or not l%(1<<a)
                            zeros+=bool(j)
                        n+=1
    print('Descent and scaling',n,'zeros with J nonzero outside descent',zeros)
    assert zeros>0


def records():
    pairs=hits=high=fit=small=0
    shifts=set()
    for p in range(5,1500,2):
        if not prime(p):
            continue
        for m in range(3,20,2):
            for k in range(1,10):
                t=2*k-1
                r=m*(p-1)-t
                if r<=m or not prime(r):
                    continue
                e=p*r
                if e%6!=1 or e%5==0:
                    continue
                x=pow(2,e//2,e)
                D=1<<k
                M=D*D//2
                assert D*x%p==1 and pow(x,m,r)==D%r
                assert e//2+k==(p//2)*(r+m)
                assert m*(e//2)==(r//2)*(m*p+1)+k
                pairs+=1
                shifts.add(t)
                Z=isqrt((m-1)//8)+1
                for u in range(1,32,2):
                    B,H=1<<u,1<<((u+1)//2)
                    for C in (1,B):
                        q=(1+B+2*C*x*x-2*H*x)%e
                        q+=e*((1+B-q)*pow(e,-1,8)%8)
                        z,rem=divmod(M*(q-1-B)+D*H-C,p)
                        assert rem==0
                        J,W,L=m*D*D*C,m*D*D*H,m*C-m*D*H+(m+t)*z
                        assert (J*x*x-W*x-L)%r==0
                        y=norm(m,D,J,W,L)
                        assert y%r==0
                        assert (p*L-r*(C-D*H))%M==0
                        if C==1:
                            assert y%2==1
                        if L%(D*D)==0:
                            assert C==B and u>=t
                        if C==B and u>=2*k+3:
                            b=min(((m+t)&-(m+t)).bit_length()-1,(u-2*k-3)//2)
                            div=1<<(2*k+2+b)
                            assert J%div==W%div==L%div==0
                            assert y%(r*div**m)==0
                            high+=1
                        if 16*q*q<B*e:
                            if 2*H<=p:
                                assert 2*abs(z)<=M*Z*H
                                R=max(m*D*D,m*D+(m+t)*M*Z//2)*max(C,H)
                                assert max(J,W,abs(L))<=R
                                assert abs(y)<=(D*D+2*D*2**m+1)*R**m
                                fit+=1
                            if C==1 or q>=2*B:
                                assert y!=0
                                small+=1
                        hits+=1
    print('Prime pairs',pairs,'offsets',sorted(shifts),'records',hits,
          'high upper',high,'size fits',fit,'separated fits',small)


def forcing():
    pre=upper=high=0
    for k in range(2,30):
        D,M,t=1<<k,1<<(2*k-1),2*k-1
        for u in range(1,81,2):
            B,H=1<<u,1<<((u+1)//2)
            for C in (1,B):
                assert (C-D*H)%M or (C==B and u>=t)
                pre+=1
            if u<t:
                continue
            assert D*H<=2*B and 2*H<=B
            for m in range(3,2*k+1,2):
                assert (m+t)**2<=4*m*B
                J,W=m*D*D*B,m*D*D*H
                for z in (0,1,m*M*B//(2*(m+t))):
                    L=m*B-m*D*H+(m+t)*z
                    assert W+abs(L)<=J
                    assert abs(seq(m,J,W,L))<=2*J**m
                    y=norm(m,D,J,W,L)
                    assert y>0
                    upper+=1
                    if u>=t+2:
                        assert L>=0 and y<=D*D*J**m
                        high+=1
    print('Forced sides',pre,'upper positivity',upper,'high estimates',high)


def example():
    # Primality certificates are in Xanthorhiza.
    p=1+12*756172*3**374
    r=3*p-8
    assert (p*r)%6==1 and (p*r)%5 and r.bit_length()-1==617
    assert 193*192**3<1<<31 and 64*192**3<1<<29
    for side in ('lower','upper'):
        ok=[]
        for u in range(1,431,2):
            B,H=1<<u,1<<((u+1)//2)
            if side=='lower':
                hit=3*((u+1)//2)+31<=617
                if hit:
                    assert 2*H<=p and 193*(192*H)**3<r
            elif u<15:
                hit=3*u+31<=617
                if hit:
                    assert 2*H<=p and 193*(192*B)**3<r
            else:
                hit=3*u<=617+4
                if hit:
                    assert 64*(192*B)**3<r*(1<<33)
            if hit:
                ok.append(u)
        assert ok==list(range(1,390 if side=='lower' else 208,2))
        print('Xanthorhiza pair',side,'through odd u =',max(ok))


if __name__=='__main__':
    descent()
    records()
    forcing()
    example()
