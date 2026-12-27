"""Independent checks of Protea's bounds on synthetic inputs."""
from math import isqrt


def primes_to(n):
    sieve = bytearray(b'\1')*(n+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p+1)
    return {p for p in range(2, n+1) if sieve[p]}


def modulus(g, u, lower, n):
    T, B, X = 2**g, 2**u, 2**(g//2+(u+3)//2)
    C = 1 if lower else B
    left = g*T*max(n, 0) + X*T + 2*C
    right = g*T*max(-n, 0) + 2*C*T*T + X
    delta = (T-1)*(2*C*(T+1)-X)-g*T*n
    assert right-left == delta
    return delta


def samples():
    # Use the full congruence modulo p*r to compute q, then discard p.
    # The signed index must determine r up to three choices.
    primes = primes_to(131072)
    tested = good = lo = hi = 0
    for p in sorted(primes):
        A = p.bit_length()-1
        K = (2*A-4)//3
        for g in range(6, A+K+1, 6):
            r = p+g
            if r not in primes:
                continue
            e, T = p*r, 2**g
            assert 2**A <= p < r <= 2*p
            for u in range(1, 2*K, 2):
                B, X = 2**u, 2**(g//2+(u+3)//2)
                for lower in [True, False]:
                    if not lower and u+g > A+K:
                        continue
                    C = 1 if lower else B
                    q = (1+B+C*pow(2,e,e)-pow(2,e//2+(u+3)//2,e)) % e or e
                    v = q+X-1-B-2*C*T
                    assert v % p == (T*q+X-T*(1+B)-2*C) % r == 0
                    n = v//p
                    delta = modulus(g,u,lower,n)
                    assert delta % r == 0
                    tested += 1
                    if 16*q*q >= B*e:
                        continue
                    good += 1
                    lo += lower
                    hi += not lower
                    assert abs(n)<2**(K+3)
                    assert 0 < abs(delta) < 2**(4*A)
                    assert delta % 4 == 2 if lower else delta > 0
    print('synthetic pairs, satisfying the size condition, lower, upper',tested,good,lo,hi)
    assert (tested, good, lo, hi) == (136399, 35, 21, 14)


def factors():
    # Check all signed indices for small cutoff pairs, independently of q.
    primes = sorted(primes_to(131072))
    seen = tested = 0
    for A in range(4,10):
        for K in range(1,(2*A-4)//3+1):
            for g in range(6,A+K+1,6):
                for u in range(1,2*K,2):
                    for lower in [True,False]:
                        if not lower and u+g>A+K:
                            continue
                        for n in range(1-2**(K+3),2**(K+3)):
                            w = abs(modulus(g,u,lower,n))
                            assert w < 2**(4*A)
                            if w == 0:
                                continue
                            big = set()
                            t = w
                            for p in primes:
                                if p*p>t:
                                    break
                                if t%p==0 and p >= 2**A:
                                    big.add(p)
                                while t%p==0:
                                    t //= p
                            assert p*p > t
                            if t>=2**A:
                                big.add(t)
                            assert len(big)<=3
                            seen = max(seen,len(big))
                            tested += 1
    assert (tested, seen) == (10073, 2)
    print('nonzero codes factored, maximum large factors seen',tested,seen)


def bounds():
    for U in range(8,5001):
        K = (25*U+45)//46
        A = 2*U-K
        assert U<=2*K and 2*A>=3*K+4
        L = (2*A+U-12)//2
        assert (5*L+17)//18<=K
        if U in [256,1024]:
            old = 30+(25*U+35)//36
            new = K+(2**31+96*(U+1)*(2*U+1)-1).bit_length()
            if U == 256:
                assert (old, new) == (208, 172)
            print('U, Oncidium and Protea ceiling exponents',U,old,new)
    for R in range(4,5001):
        for T,U,A,K,F,G in [
                (23*R//5,R,23*R//10,(7*R+9)//10,(7*R+8)//9,3*R),
                (141*R//25,7*R//5,141*R//50,(9*R+9)//10,(44*R+44)//45,93*R//25)]:
            assert U<=2*K and 2*A>=3*K+4 and G<=A+K and 2*A<=T
            assert (5*((T+U-12)//2)+17)//18+1<=F
            assert 4*U <= T and 2*U <= G and A+K <= 4*R
            assert R+1<=26*2**(R//26)
            assert K+2*(R//26)<=F
            assert 96*(U+1)*(A+K+1)*2**K<=2**(20+F)
            assert 2**30+2**22+2**13+2**20<=2**31
            if R==256:
                if U == R:
                    assert (G-U, G, 31+F) == (512, 768, 231)
                print('R, width, all-side gap, lower gap, class exponent',R,U,G-U,G,31+F)
    print('fixed and both joint budgets checked through 5000')


if __name__=='__main__':
    samples()
    factors()
    bounds()
