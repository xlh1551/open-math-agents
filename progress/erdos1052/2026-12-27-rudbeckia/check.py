"""Arithmetic checks for the Rudbeckia bounds. No Data witness is used."""
from math import isqrt


def sample_primes(n):
    sieve = bytearray(b'\1')*(n+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    return {p for p in range(2, n+1) if sieve[p]}


def sign(p):
    return 1 if p%8 in (1,7) else -1


def terms(g,u,sp,sr,lower,n):
    T, B, V = 2**(g//2), 2**u, 2**((u+3)//2)
    C = 1 if lower else B
    E,F = (V*T,0) if sp==1 else (0,V*T)
    P,N = int(sr==1),int(sr==-1)
    a,b = max(n,0),max(-n,0)
    J = 4*C*T**3*P + 2*E + g*b
    W = 4*C*T**3*N + 4*C + 2*F + g*a
    L = J**2+W**2+4*T**5*V**2*N
    S = 2*J*W+4*T**5*V**2*P
    assert L-S == (4*C*(sr*T**3-1)+2*sp*V*T-g*n)**2 - 4*sr*T**5*V**2
    if sr==-1:
        assert L>S
    elif lower and n%4==2:
        assert (J-W)%4==2 and (L-S)%16==4
    elif not lower and T>=4 and 4*a<B*T*T:
        assert J>W+V*T**3 and L>S
    elif not lower and T==1 and 0<n<V:
        assert (L<S if sp==1 else L>S)
    return J,W,L,S


def congruences():
    primes=sample_primes(524288)
    seen=lower_hits=upper_hits=0
    signs={(i,j):0 for i in (1,-1) for j in (1,-1)}
    for p in sorted(primes):
        if p<128 or p>=262144:
            continue
        A=p.bit_length()-1
        K=A
        for g in range(1,K+1,2):
            r=2*p-g
            if r not in primes or p*r%6!=1:
                continue
            assert g!=3 and p<r<2*p
            sp,sr=sign(p),sign(r)
            e,T=p*r,2**(g//2)
            x=pow(2,e//2,8*e)
            assert (x*T-sp)%p==0 and (x*x-sr*T)%r==0
            for u in range(1,2*(K-g+1),2):
                B,V=2**u,2**((u+3)//2)
                assert 2*g+u<=2*K+1 and 2*B*T*T<=2**(2*K)
                for lower in (True,False):
                    C=1 if lower else B
                    q=(1+B+2*C*x*x-V*x)%(8*e) or 8*e
                    delta=T*T*(q-1-B)+sp*V*T-2*C
                    assert delta%p==0 and (q-1-B)%8==0
                    n=delta//p
                    J,W,L,S=terms(g,u,sp,sr,lower,n)
                    assert (J-W-2*V*T*T*x)%r==0 and (L-S)%r==0
                    seen+=1
                    signs[sp,sr]+=1
                    if lower:
                        assert n%4==2
                    if 16*q*q>=B*e or (not lower and q<=8*B):
                        continue
                    lower_hits+=lower
                    upper_hits+=not lower
                    v=(u+1)//2
                    assert 4*q<p*2**v and abs(n)<2**(K+1)
                    if not lower:
                        assert n>0 and 4*n<B*T*T and (T>1 or n<V)
                    assert 0<abs(L-S)<2**(8*A)
    print('Congruences, lower and upper small quotients, Euler pairs',seen,lower_hits,upper_hits,signs)
    assert (seen, lower_hits, upper_hits)==(273356, 55, 5) and all(signs.values())


def records():
    rows=valid=0
    cases=[0]*4
    for K in range(1,9):
        A=max(7,K)
        D=2**A
        for g in range(1,K+1,2):
            if g==3:
                continue
            T=2**(g//2)
            assert g==1 or (g<=2*T and T>=4)
            for u in range(1,2*(K-g+1),2):
                B,V=2**u,2**((u+3)//2)
                assert V<=2*B and T*T<=2**(K-1) and 2*B*T*T<=2**(2*K)
                for sp in (1,-1):
                    for sr in (1,-1):
                        for lower in (True,False):
                            for n in range(1-2**(K+1),2**(K+1)):
                                J,W,L,S=terms(g,u,sp,sr,lower,n)
                                rows+=1
                                assert max(J,W)<=16*D**3 and max(L,S)<=528*D**6<2**(8*A)
                                if lower and n%4!=2:
                                    continue
                                if not lower and not (n>0 and 4*n<B*T*T and (T>1 or n<V)):
                                    continue
                                valid+=1
                                assert L!=S
                                cases[0 if sr==-1 else 1 if lower else 2 if g==1 else 3]+=1
    print('Signed records, obeying necessary restrictions, by nonzero case',rows,valid,cases)
    assert (rows,valid)==(185016,34908) and all(cases)


def ceilings():
    for U in range(8,5001):
        K=(25*U+45)//46
        A=2*U-K
        assert K>=1 and A>=7 and 2*K+1<=A and U<=2*K
        assert (5*((2*A+1+U-12)//2)+17)//18<=K
        assert 3*K+4<=2*A and A+K==2*U
        sharp=2**31+320*(U+1)*(2*U+1)+224*(U+1)*(K+1)
        simple=2**31+544*(U+1)*(2*U+1)
        assert sharp<=simple
        if U==256:
            assert (K,K-(U-1)//2)==(140,13)
            assert sharp*2**K<=simple*2**K<=2**172
        if U in (256,1024):
            print('U, largest offsets at low and full odd width, ceiling exponent',U,K,K-(U-1)//2,K+(2**31+544*(U+1)*(2*U+1)-1).bit_length())
    for R in range(4,5001):
        for T,U,A,K,F in [
                (23*R//5,R,23*R//10,(7*R+9)//10,(7*R+8)//9),
                (141*R//25,7*R//5,141*R//50,(9*R+9)//10,(44*R+44)//45)]:
            assert K>=1 and A>=7 and 2*K+1<=A and 2*A<=T and U<=2*K and K<=R
            assert K+2*(R//26)<=F
            assert 224*(U+1)*(K+1)*2**K<=2**(20+F)
            assert 2**30+2**22+2**13+2**20+2**22+2**20<=2**31
            assert 4*U<=T and 3*K+4<=2*A and A>=8 and A+K<=4*R
            assert (5*((T+U-12)//2)+17)//18+1<=F
            if R==256 and U==256:
                assert (K,K-(U-1)//2,31+F)==(180,53,231)
            if R==256:
                print('R, U, largest offsets at low and full odd width, class exponent',R,U,K,K-(U-1)//2,31+F)
    print('Fixed and joint ceilings verified through 5000')


if __name__=='__main__':
    congruences()
    records()
    ceilings()
