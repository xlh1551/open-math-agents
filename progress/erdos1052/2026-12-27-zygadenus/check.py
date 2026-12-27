"""Bounded signed-residue arithmetic for Zygadenus. No candidate Data assumed."""
from math import gcd, isqrt


def floor(g,p,a,b):
    return g*((g*p*(a+8-b%8)+7)%8+1)


def test_floors():
    count=0
    for g in (1,15):
        for p in range(1,64,2):
            for a in range(8):
                for b in range(8):
                    c=floor(g,p,a,b)
                    assert 1<=c<=120 and c==next(g*j for j in range(1,9) if (g*p*j+b-a)%8==0)
                    for z in range(c,c+8*g*15,8*g):
                        assert z>=c and z%g==0 and (z*p+b-a)%8==0
                    count+=1
    print('Minimal residue floors',count)


def parameters(neg,up,t,u,sig):
    U=1<<u
    i,k,f=0,t+u*up,(t+u)//2+1
    if neg:
        if up:
            i,k=max(0,t-u),max(0,u-t)
            f=(i+k)//2+1
        else:
            i,k=t,0
    H=1<<i
    F=1<<f
    A=H*(1+U)+(1<<k)
    Q0=U<<36 if up else 1<<42
    assert F<=A
    if neg and up:
        assert A+F<=H*Q0
    a=F if sig==1 else 0
    b=(1<<k)+(F if sig<0 else 0)
    return H,Q0,a,b


def pairs():
    records=aligned=reverse=fit=zero=0
    dirs=set()
    for p in range(7,257,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        for den in (1,2,6,10,14):
            L,rem=divmod(p-1,den)
            if rem or L%2 or pow(2,L,p)!=1:
                continue
            for m in (1,2,3,5,6,9,41):
                for neg in (False,True):
                    for t in (1,3,5,7,35,37,61,95):
                        r=m*L+(-t if neg else t)
                        e=p*r
                        if r<1 or e%6!=1 or not e%5:
                            continue
                        N=(e+(t if neg else -t))//2
                        sig=1 if pow(2,N,p)==1 else -1
                        assert pow(2,N,p)==sig%p
                        g=15 if sig==1 and N%4==0 else 1
                        if den==1 and m%2 and p%4==1:
                            assert g==15
                        for up in (False,True):
                            for u in (1,3,7,19,23,41,53,81):
                                H,Q0,a,b=parameters(neg,up,t,u,sig)
                                U=1<<u
                                C=U if up else 1
                                target=1+U+pow(2,e,15)*C-pow(2,e//2+(u+3)//2,15)
                                q=(1+U+(b-a)*pow(H,-1,p))%p
                                q+=p*((1+U-q)*pow(p,-1,8)%8)
                                q+=8*p*((target-q)*pow(8*p,-1,15)%15)
                                q+=120*p*(Q0//(120*p)+1)
                                assert q>Q0 and (q-1-U)%8==0 and (q-target)%15==0
                                assert (pow(2,e//2,p)*(1<<((u+3)//2))+q-1-U-pow(2,e,p)*C)%p==0
                                x=H*q+a
                                y=H*(1+U)+b
                                assert (x-y)%(g*p)==0 and x<=y+H*q
                                direct=floor(g,p,a,b)
                                rev=floor(g,p,b,a)
                                if x==y:
                                    zero+=1
                                    continue
                                if y>x:
                                    assert y-x>=p*rev and y>H*Q0+a+p*rev
                                    reverse+=1
                                else:
                                    assert x-y>=p*direct
                                if y<=H*Q0+a+p*rev and (U*H*H*r<=4096*direct**2*p):
                                    assert x>y and 4096*q*q>U*e
                                    fit+=1
                                if not neg and y<=H*Q0+a+p*rev:
                                    assert 1<<t<2*(p<<43)
                                records+=1
                                aligned+=(g==15)
                                dirs.add((neg,up,den==1,sig))
    assert len(dirs)==16
    print('Signed nonzero records',records,'aligned',aligned,'reverse',reverse,
          'arithmetic fits',fit,'synthetic ties',zero,'directions',len(dirs))


def bounds():
    count=0
    for neg,m,t,r0 in ((True,3,1,5),(False,41,37,1)):
        for up in (False,True):
            cap=24 if neg and up else 20
            for u in range(1,cap+1,2):
                for sig in (-1,1):
                    H,Q0,a,b=parameters(neg,up,t,u,sig)
                    floor0=floor(15,r0,a,b)
                    assert (H*H*m<<u)<=4096*floor0**2
                    y=H*(1+(1<<u))+b
                    if neg or not up:
                        assert y<=H*Q0+a
                    else:
                        assert y<=120<<(u+31)
                        for logp in range(0,150):
                            if u+88<=2*logp+7:
                                assert logp>=u+31 and y<=120<<logp
                    count+=1
    print('Example branch checks',count)


def certificate(n,F,ell,a):
    assert F*F>n and (n-1)%F==0
    assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//ell,n)-1,n)==1


def lucas7(z,X):
    def mul(A,B):
        a,b,c,d=A
        x,y,w,v=B
        return ((a*x+b*w)%z,(a*y+b*v)%z,(c*x+d*w)%z,(c*y+d*v)%z)
    def power(M,n):
        Y=(1,0,0,1)
        while n:
            if n&1:
                Y=mul(Y,M)
            M=mul(M,M)
            n//=2
        return Y
    assert (z+1)%X==0 and (X-1)**2>z and z%7
    Y=power((4,-1,1,0),(z+1)//7)
    assert power(Y,7)==(1,0,0,1)
    assert gcd((Y[0]-1)*(Y[3]-1)-Y[1]*Y[2],z)==1


def examples():
    for neg,m,t,A in ((True,3,1,2108119),(False,41,37,2434950)):
        if neg:
            X=7**215
            p=1+4*A*X
            z=6*A*X-1
            r=1+2*z
            assert p%8==5
            certificate(p,X,7,2)
            lucas7(z,X)
        else:
            X=3**373
            p=1+36*A*X
            z=1+41*A*X
            r=1+36*z
            assert p%8==1
            certificate(p,X,3,2)
            certificate(z,X,3,3)
        certificate(r,z,z,2)
        assert r==m*(p-1)+(-t if neg else t)
        e=p*r
        N=(e+(t if neg else -t))//2
        assert e%6==1 and e%5 and N%4==0 and pow(2,N,p)==1
        print('Prime pair',m,'offset',-t if neg else t,'bits',p.bit_length(),
              r.bit_length(),'s',e.bit_length()-1)


if __name__=='__main__':
    test_floors()
    pairs()
    bounds()
    examples()
