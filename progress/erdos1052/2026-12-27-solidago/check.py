"""Independent arithmetic for the Solidago count. No Data witnesses."""
from math import isqrt
from collections import Counter


def sieve(n):
    prime = bytearray(b'\1')*(n+1)
    prime[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if prime[p]:
            prime[p*p::p] = bytes((n-p*p)//p+1)
    return prime


def value(m, g, u, lower, n):
    h = m+g-1
    T, B, H = 2**(h//2), 2**u, 2**((u+1)//2)
    J, W = m*(1 if lower else B), m*H
    L = J*T*T-W*T-4*g*n
    a,b = 2,W
    for _ in range(m):
        a,b = b,W*b+J*L*a
    Y = J**m-T*a+T*T*(-L)**m
    if lower:
        assert Y%2
    elif 4*n<m*B:
        assert L>=J and a>=0 and Y<0
    return J,W,L,a,Y


def congruences():
    prime = sieve(32*(2**20+5000))
    signs, hits, shifts = Counter(), Counter(), set()
    for A in range(7,21):
        D = 2**A
        for p in [p for p in range(D,min(2*D,D+5000)) if prime[p]][:96]:
            for m in range(3,32,2):
                for g in range(2,2*A-m+2,2):
                    r = m*p+g
                    e = p*r
                    if not prime[r] or e%6!=1:
                        continue
                    shifts.add(m)
                    h = m+g-1
                    T = 2**(h//2)
                    x = pow(2,e//2,8*e)
                    assert x%p==T%p and T*pow(x,m,r)%r==1
                    for u in range(1,2*A,2):
                        B,H = 2**u,2**((u+1)//2)
                        for lower in (True,False):
                            C = 1 if lower else B
                            q = (1+B+2*C*x*x-2*H*x)%(8*e)
                            z = q+2*H*T-(1+B+2*C*T*T)
                            assert g==2*(g//2) and u==2*(u//2)+1
                            assert g//2<A and u//2<A
                            assert q>0 and z%(8*p)==0
                            n = z//(8*p)
                            J,W,L,w,Y = value(m,g,u,lower,n)
                            assert (J*x*x-W*x-L)%r==0
                            alpha,beta = J*x%r,(W-J*x)%r
                            assert (alpha*beta+J*L)%r==0
                            assert w%r==(pow(alpha,m,r)+pow(beta,m,r))%r
                            assert Y%r==0
                            signs[lower]+=1
                            if (not lower and u+h>2*A) or 16*q*q>=B*e:
                                continue
                            hits[lower]+=1
                            assert q<2*p*D and q<2*p*B and abs(n)<D
                            assert lower or 4*n<B
                            assert 0<abs(Y)<2**(5*m*A)
    print('Congruences lower, upper',signs[True],signs[False],'meeting size conditions',hits[True],hits[False])
    assert shifts==set(range(3,32,2)) and all(hits.values()) and len(hits)==2


def records():
    counts = Counter()
    for m in list(range(3,32,2))+[41,63,65,81,127,171,255]:
        Z = 1 if m<=63 else m
        assert m+1<=64*Z*Z and Z<=m
        for K in (1,2,4,7,12,17):
            X = 2**K
            for g in (2,4,6,22):
                h = m+g-1
                for u in range(1,2*K,2):
                    B,H,T = 2**u,2**((u+1)//2),2**(h//2)
                    for lower in (True,False):
                        A = max(K,7,h-K+(0 if lower else u))
                        D = 2**A
                        assert g<=T<=D and m<=D and H<=X and T*T<=D*X
                        for n in {-Z*X+1,-1,0,1,Z*X-1,min(Z*X-1,(m*B-1)//4)}:
                            if not lower and 4*n>=m*B:
                                continue
                            J,W,L,w,Y = value(m,g,u,lower,n)
                            assert J<=D**3 and W<=D**2 and abs(L)<=6*D**3
                            assert abs(w)<=2*(8*D**3)**m and 0<abs(Y)<2**(5*m*A)
                            counts[m>31]+=1
    print('Signed records, 15 odd slopes and extra slopes',counts[False],counts[True])


def budgets():
    for U in range(8,5001):
        K = (25*U+45)//46
        A = 2*U-K
        assert A>=7 and 3*K+4<=2*A and U<=2*K
        assert (5*((2*A+4+U-12)//2)+17)//18<=K
        cap = (5*((2*A+4+U-12)//2)+17)//18
        assert sum(5*m for m in range(3,32,2))==1275
        assert 4*((A+K)//2)*((U+1)//2)<=(U+1)*(A+K+1)
        coefficient = (544+1275)*(U+1)*(2*U+1)
        bound = 2**(31+cap)+coefficient*2**K
        assert bound<=(2**31+coefficient)*2**K
        if U in (256,1024):
            print('U, K, count exponent',U,K,(bound-1).bit_length())
        if U==256:
            assert cap==138 and K==140 and bound<=2**170
    for R in range(4,5001):
        for T,U,A,K,f in [
                (23*R//5,R,23*R//10,(7*R+9)//10,(7*R+8)//9),
                (141*R//25,7*R//5,141*R//50,(9*R+9)//10,(44*R+44)//45)]:
            a,b = A-2,K+2
            assert a>=7 and b<=a and U<=2*b and 2*a+4<=T
            assert U<=2*R and a+b<=4*R and K+2*(R//26)<=f
            assert 1275*(U+1)*(a+b+1)*2**b<=2**(26+f)
            assert 2**30+2**22+2**13+2**20+2**22+2**20+2**26<=2**31
            if R==256:
                print('R, U, span, class exponent',R,U,A+K,31+f)
    print('Ceilings verified through 5000')


if __name__=='__main__':
    congruences()
    records()
    budgets()
