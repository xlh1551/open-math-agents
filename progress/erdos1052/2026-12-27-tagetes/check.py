"""Independent Tagetes checks on synthetic integers, without Data witnesses."""
from collections import Counter
from math import gcd, isqrt


def seq(J,W,L,m):
    a,b = 2,W
    for _ in range(m):
        a,b = b,W*b+J*L*a
    return a


def val(x):
    assert x
    return (abs(x)&-abs(x)).bit_length()-1


def check_lower(m,g,H,L):
    k = m//gcd(m,4)
    t = (m+g-1)//2
    v = val(k)
    l = min(v,val(L)) if L else v
    W = k*H
    E,F = m*v,2*t+m*l
    w = seq(k,W,L,m)
    half = seq(k,W,L,m//2)
    assert w == half**2-2*(-k*L)**(m//2)
    assert w%(1<<((v+l)*m//2))==0
    if E==F:
        assert m in (8,24) and g==1 and l==0
        b = m//8
        for d in (b,2*b,4*b):
            a = seq(k,W,L,d)
            r = seq(k,W,L,2*d)
            assert a and r==a*a-2*(-k*L)**d
            for s in (2**d,-2**d):
                f = k**(2*d)-s*r+s*s*(-L)**(2*d)
                assert f == (k**d+s*(-L)**d)**2-s*a*a and f!=0
                if s>0 and d!=b:
                    z=isqrt(s)
                    assert z*z==s
                    assert f==(k**d-z*a+s*(-L)**d)*(k**d+z*a+s*(-L)**d)
    for s in (2**t,-2**t):
        y = k**m-s*w+s*s*(-L)**m
        assert y == (k**(m//2)+s*(-L)**(m//2))**2-s*half**2
        if s>0 and t%2==0:
            z = 2**(t//2)
            assert y==(k**(m//2)-z*half+s*(-L)**(m//2))*(k**(m//2)+z*half+s*(-L)**(m//2))
        assert y and (E==F or val(y)==min(E,F))
    return (E>F)-(E<F)


def terms(m,g,u,lo,sp,sr,n):
    d = gcd(m,4)
    k = m//d
    B,H,T = 2**u,2**((u+1)//2),2**((m+g-1)//2)
    J,W = k*(1 if lo else B), k*H
    L = J*T*T-sp*W*T-(4//d)*g*n
    a = seq(J,W,L,m)
    y = J**m-sr*T*a+T*T*(-L)**m
    if lo:
        assert y
    elif 4*n<m*B:
        assert L>=J+W and 0<=a<=2*L**m and y>0
    return J,W,L,y


def powers():
    counts = Counter()
    for m in range(4,31,2):
        for g in range(1,36,2):
            if m==16 and g%6!=3:
                continue
            for H in (2,4,8,32,1024):
                for L in range(-64,65):
                    counts[check_lower(m,g,H,L)]+=1
    print('Lower records by E<F, E=F, E>F',counts[-1],counts[0],counts[1])
    assert all(counts[i] for i in (-1,0,1))


def congruences():
    N = 32*(2**19+5000)
    prime = bytearray(b'\1')*(N+1)
    prime[:2] = b'\0\0'
    for p in range(2,isqrt(N)+1):
        if prime[p]:
            prime[p*p::p] = bytes((N-p*p)//p+1)
    count = good = short = 0
    multipliers, signs = set(),set()
    for A in (7,10,13,16,19):
        D=2**A
        for p in [p for p in range(D,min(2*D,D+5000)) if prime[p]][:96]:
            for m in range(4,31,2):
                for g in range(1,2*A-m+2,2):
                    r=m*p+g
                    e=p*r
                    if not prime[r] or e%6!=1:
                        continue
                    multipliers.add(m)
                    h=m+g-1
                    x,T=pow(2,e//2,8*e),2**(h//2)
                    sp=1 if p%8 in (1,7) else -1
                    sr=1 if r%8 in (1,7) else -1
                    signs.add((sp,sr))
                    assert (x-sp*T)%p==0 and (T*pow(x,m,r)-sr)%r==0
                    assert m!=16 or g%6==3
                    for u in range(1,2*A,2):
                        H,B=2**((u+1)//2),2**u
                        for lo in (True,False):
                            C=1 if lo else B
                            q=(1+B+2*C*x*x-2*H*x)%(8*e)
                            n,z=divmod(q+sp*2*H*T-1-B-2*C*T*T,8*p)
                            assert z==0 and q>0
                            J,W,L,y=terms(m,g,u,lo,sp,sr,n)
                            assert (J*x*x-W*x-L)%r==0 and y%r==0
                            count+=1
                            if 16*q*q>=B*e or (not lo and u+h>2*A):
                                continue
                            assert abs(n)<D and (lo or 4*n<m*B)
                            assert 0<abs(y)<2**(5*m*A)
                            K=max((u+1)//2,h+(0 if lo else u)-A)
                            assert K<=A and abs(n)<2**K
                            assert g//2<(A+K)//2 and g==2*(g//2)+1
                            assert u//2<K and u==2*(u//2)+1
                            if K>=3 and K+4<=A:
                                assert 8*abs(n)<3*2**K
                                short+=1
                            good+=1
    print('Congruences, size-compatible, multipliers, sign pairs',count,good,len(multipliers),len(signs))
    print('Size-compatible cases with the shorter index limit',short)
    assert len(multipliers)==14 and len(signs)==4 and short>0 and good>=short


def rates():
    assert 20*sum(range(4,31,2))==4760
    assert 20*sum(m for m in range(4,31,2) if m%8)==3800
    U,K=256,140
    A=2*U-K
    cap=(5*((2*A+4+U-12)//2)+17)//18
    assert cap==138 and A>=K+4 and K>=3
    rect=2**(31+cap)
    rows=(U+1)*(2*U+1)*2**K
    assert rect+1819*rows<=2**170
    assert rect+(1819+4760)*rows<=2**171
    assert 4760*3==1785*8
    assert rect+(1819+1785)*rows<=2**170
    for u in range(8,5001):
        k=(25*u+45)//46
        a=2*u-k
        assert k>=3 and k+4<=a and 3*k+4<=2*a and u<=2*k
        assert (5*((2*a+4+u-12)//2)+17)//18<=k
        assert 4760*3*2**(k-3)+1819*2**k==3604*2**k
    for R in range(4,5001):
        for U,A,K,f in [(R,23*R//10,(7*R+9)//10,(7*R+8)//9),
                        (7*R//5,141*R//50,(9*R+9)//10,(44*R+44)//45)]:
            assert 4760*(U+1)*(A+K+1)*2**(K+2)<=2**(28+f)
            assert 1275*(U+1)*(A+K+1)*2**(K+2)<=2**(26+f)
    assert 2**30+2**22+2**13+2**20+2**22+2**20+2**26+2**28<=2**31
    print('U=256 gives exponent 170 for all multipliers 1 to 31. Fixed and joint bounds checked through 5000.')


if __name__=='__main__':
    powers()
    congruences()
    rates()
