"""Independent arithmetic checks for Quesnelia. No witness of a height failure is assumed."""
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


def terms(g, u, sp, sr, lower, n):
    a, b = max(n,0), max(-n,0)
    B, T, V = 2**u, 2**((g+1)//2), 2**((u+3)//2)
    C = 1 if lower else B
    E, F = (V*T,0) if sp==1 else (0,V*T)
    P, N = int(sr==1), int(sr==-1)
    J = 4*C*T**3 + 2*T*F + 8*g*T*b + 4*C*N
    W = 2*T*E + 8*g*T*a + 4*C*P
    L = J**2 + W**2 + 4*T*V**2*N
    S = 2*J*W + 4*T*V**2*P
    assert L-S == (4*C*(T**3-sr)-2*sp*V*T**2-8*g*T*n)**2 - 4*T*V**2*sr
    if sr==-1:
        assert L>S
    elif lower:
        assert L%32==16 and S%32==0
    elif 8*a<B:
        assert J>W+2*V*T and L>S
    return J,W,L,S


def congruences():
    primes = sample_primes(262144)
    seen = low = high = 0
    counts = {(a,b):0 for a in (1,-1) for b in (1,-1)}
    for p in sorted(primes):
        if p<128 or p>=131000:
            continue
        A = p.bit_length()-1
        K, sp = A, sign(p)
        H = A+K
        for g in range(1,H+1,2):
            r = 2*p+g
            if r not in primes:
                continue
            sr = sign(r)
            e, T = p*r, 2**((g+1)//2)
            x = pow(2,e//2,e)
            assert (x-sp*T)%p==0 and (T*x*x-sr)%r==0
            for u in range(1,2*K,2):
                B, V = 2**u, 2**((u+3)//2)
                for lower in (True,False):
                    if not lower and u+g>H:
                        continue
                    C = 1 if lower else B
                    q = (1+B+C*pow(2,e,8*e)-V*pow(2,e//2,8*e))%(8*e) or 8*e
                    delta = q+sp*V*T-1-B-2*C*T*T
                    assert delta%(8*p)==0 and (q-1-B)%8==0
                    n = delta//(8*p)
                    J,W,L,S = terms(g,u,sp,sr,lower,n)
                    assert (J+2*T*V*x-W)%r==0 and (L-S)%r==0
                    seen += 1
                    if 16*q*q>=B*e:
                        continue
                    low += lower
                    high += not lower
                    counts[sp,sr] += 1
                    assert abs(n)<2**(K+1) and 8*n<B
                    assert 0<abs(L-S)<2**(8*A)
    print('Congruences, size-compatible lower and upper, grouped by Euler signs',seen,low,high,counts)
    assert (seen, low, high) == (708422, 660, 78) and all(counts.values())


def codes():
    seen = 0
    for A in (7,8,9):
        for K in range(1, min(5,A)+1):
            H = A+K
            D = 2**H
            for g in range(1,H+1,2):
                T = 2**((g+1)//2)
                for u in range(1,2*K,2):
                    B,V = 2**u,2**((u+3)//2)
                    assert V<=2*B and V*T<=4*D and g<=T
                    for lower in (True,False):
                        if not lower and u+g>H:
                            continue
                        for sp in (1,-1):
                            for sr in (1,-1):
                                for n in range(1-2**(K+1),2**(K+1)):
                                    J,W,L,S = terms(g,u,sp,sr,lower,n)
                                    assert max(J,W)<=36*D*T
                                    assert max(L,S)<=5312*D**3<2**(8*A)
                                    if lower or 8*n<B:
                                        assert abs(L-S)>0
                                    seen += 1
    assert seen == 130908
    print('Signed codes, including both sides and all Euler signs',seen)


def budgets():
    for U in range(8,5001):
        K = (25*U+45)//46
        A = 2*U-K
        assert U<=2*K and 2*A>=3*K+4 and 7<=A and K<=A
        assert (5*((2*A+1+U-12)//2)+17)//18<=K
        if U in (256,1024):
            power = K+(2**31+320*(U+1)*(2*U+1)-1).bit_length()
            if U == 256:
                assert power == 172
            print('Fixed width and ceiling exponent',U,power)
    for R in range(4,5001):
        for T,U,A,K,F,G in [
                (23*R//5,R,23*R//10,(7*R+9)//10,(7*R+8)//9,3*R),
                (141*R//25,7*R//5,141*R//50,(9*R+9)//10,(44*R+44)//45,93*R//25)]:
            B,L = A-1,K+1
            assert B>=7 and L<=B and U<=2*L and G<=B+L<=4*R and 2*B+1<=T
            assert 4*U<=T and 2*U<=G and 2*A<=T and 3*K+4<=2*A
            assert (5*((T+U-12)//2)+17)//18+1<=F
            assert K+2*(R//26)<=F
            assert 224*(U+1)*(B+L+1)*2**L<=2**(22+F)
            assert 2**30+2**22+2**13+2**20+2**22<=2**31
            if R==256:
                if U == R:
                    assert (G-U,G,31+F) == (512,768,231)
                print('R, width, both-side and lower offsets, class exponent',R,U,G-U,G,31+F)
    print('Fixed and both joint budgets verified through 5000')


if __name__=='__main__':
    congruences()
    codes()
    budgets()
