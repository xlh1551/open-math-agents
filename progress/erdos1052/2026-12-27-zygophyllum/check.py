"""Arithmetic checks for Zygophyllum. Synthetic records do not assert Data."""
from math import isqrt


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def seq(m,j,w,l):
    a,b=2,w
    for _ in range(m):
        a,b=b,w*b+j*l*a
    return a


def norm(m,j,w,l):
    return 4*j**m-2*seq(m,j,w,l)+(-l)**m


def descent():
    n=zero=0
    for m in range(3,23):
        for j in range(-8,9):
            for w in range(-8,9):
                for l in range(-8,9):
                    y=norm(m,j,w,l)
                    assert y or not (j or w or l)
                    assert norm(m,2*j,2*w,2*l)==y<<m
                    if l%2==0:
                        assert (seq(m,j,w,l)-w**m)%2==0
                        if w%2==0:
                            assert seq(m,j,w,l)%4==0
                    assert y%8 or not ((j|w|l)%2)
                    if m==3:
                        assert y==4*j**3-2*w**3-6*j*w*l-l**3
                    zero+=not y
                    n+=1
    print('Descent and homogeneity',n,'zero triples',zero)


def records():
    pairs=hits=high=fit=neg=0
    mult=set()
    for p in range(5,8000,2):
        if not prime(p):
            continue
        for m in range(3,32,2):
            r=m*(p-1)-1
            if not prime(r):
                continue
            e=p*r
            if e%6!=1 or e%5==0:
                continue
            assert p%6==5 and m%3==0
            x=pow(2,e//2,e)
            assert 2*x%p==1 and pow(x,m,r)==2
            assert e//2+1==(p//2)*(r+m)
            assert m*(e//2)==(r//2)*(m*p+1)+1
            pairs+=1
            mult.add(m)
            Z=isqrt((m-1)//8)+1
            assert m<=8*Z*Z
            for u in range(1,31,2):
                B,H=1<<u,1<<((u+1)//2)
                assert H*H==2*B
                for C in (1,B):
                    q=(1+B+2*C*x*x-2*H*x)%e
                    q+=e*((1+B-q)*pow(e,-1,8)%8)
                    z,rem=divmod(2*q+2*H-2-2*B-C,p)
                    assert rem==0 and q%8==(1+B)%8
                    J,W,L=4*m*C,4*m*H,m*C-2*m*H+(m+1)*z
                    assert (J*x*x-W*x-L)%r==0
                    y=norm(m,J,W,L)
                    assert y and y%r==0
                    large=(C==B and u>=9)
                    div=(64 if m%4==3 else 32) if large else 1
                    assert J%div==W%div==L%div==0
                    assert y%(div**m*r)==0
                    hits+=1
                    high+=large
                    if 2*H<=p and 16*q*q<B*e:
                        assert abs(z)<=Z*H
                        D=4*m*Z*max(C,H)
                        assert max(J,W,abs(L))<=D
                        assert abs(y)<=(5+4*2**m)*D**m
                        fit+=1
                        neg+=z<0
    print('Prime pairs',pairs,'multipliers',sorted(mult),'synthetic records',hits,
          'high upper',high,'fitting size',fit,'negative z among fits',neg)


def sizes():
    n=neg=high=0
    for m in range(3,100,2):
        Z=isqrt((m-1)//8)+1
        for u in range(1,46,2):
            B,H=1<<u,1<<((u+1)//2)
            for C in (1,B):
                X=max(C,H)
                D=4*m*Z*X
                for z in (-Z*H,-H,0,H,Z*H):
                    J,W,L=4*m*C,4*m*H,m*C-2*m*H+(m+1)*z
                    assert max(J,W,abs(L))<=D
                    assert abs(seq(m,J,W,L))<=2*(2*D)**m
                    y=norm(m,J,W,L)
                    assert 0<abs(y)<=(5+4*2**m)*D**m
                    if C==B and u>=9:
                        div=64 if m%4==3 else 32
                        assert div*H<=D and y%(div**m)==0
                        high+=1
                    n+=1
                    neg+=z<0
    print('Coefficient tests',n,'negative',neg,'high upper',high)


def example():
    X=7**215
    A=2108119
    p=1+4*A*X
    r=3*p-4
    # The previous package checks primality for this pair.
    assert (p*r)%6==1 and (p*r)%5 and p.bit_length()==627 and r.bit_length()==629
    assert 37*12**3==63936<2**16
    for C in ('lower','upper'):
        ok=[]
        for u in range(1,701,2):
            H=1<<((u+1)//2)
            v=(u+1)//2 if C=='lower' else u
            div=64 if C=='upper' and u>=9 else 1
            exp=3*v+16
            if exp<=r.bit_length()-1+(18 if div==64 else 0):
                assert 2*H<=p and 63936*(1<<v)**3<r*div**3
                ok.append(u)
        end=407 if C=='lower' else 209
        assert ok==list(range(1,end+1,2))
        print('Zygadenus prime pair',C,'through odd u =',end,'binary logs',
              p.bit_length()-1,r.bit_length()-1)


if __name__=='__main__':
    descent()
    records()
    sizes()
    example()
