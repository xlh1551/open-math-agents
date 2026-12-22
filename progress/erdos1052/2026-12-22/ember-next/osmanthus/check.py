"""Test denominator reduction, exact order and quotient using integer arithmetic."""
from math import gcd

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def primes(n):
    for p in range(2,n+1):
        if n%p == 0:
            yield p
            while n%p == 0:
                n //= p
        if n == 1:
            break


def coeffs(a,b,g,n):
    f=[1,-a]
    for i in range(n-1):
        f.append(-a*f[-1]-b*f[-2]+g*sum(f[k]*f[i-k] for k in range(i+1)))
    return f


def trial(Q,l,P,a,b,t,w):
    L=2**l-1
    f=coeffs(a,b*Q,P*P*2**t, min(2*l-2,24))
    n=next(i for i,x in enumerate(f) if L*P*x%Q**(i+1))
    assert 0<n and n+2<=2*l
    delta=P*sum(Q**(n-i)*2**(i*w)*f[i] for i in range(n+1))
    den=Q**(n+1)
    g=gcd(den,delta)
    D=den//g
    xi=delta//g
    assert gcd(D,xi)==1
    J=2**((n+1)*w)
    d=pow(den,-1,J)*delta%J if J>1 else 0
    assert (D*d-xi)%J==0
    G=gcd(D,L)
    T=D//G
    assert T>1 and Q**2*(n+2)%T==0
    assert pow(2,l*T,D)==1
    assert D+1<2**(l*T) if l*T<=D.bit_length()+2 else True
    # The test at each maximal proper divisor suffices for exact order.
    for p in primes(T):
        assert Q%p==0 and G%p==0
        assert pow(2,l*(T//p),D)!=1
        assert pow(2,l*T,D*p)!=1
    for i in range(1,min(T,20)+1):
        assert (pow(2,l*i,D)==1)==(i%T==0)
    return T,g,n


tests=cancelled=small=late=0
for Q in range(3,112,2):
    l=1
    while pow(2,l,Q)!=1:
        l+=1
    for k in [1,2,3,9,27]:
        for P in [-7,1,3]:
            if gcd(Q,P)>1:
                continue
            for a in [0,1,3,7]:
                for w in [0,13]:
                    T,g,n=trial(Q,l*k,P,a,3-a,k%4,w)
                    tests+=1
                    cancelled+=g>1
                    small+=T<8
                    late+=n>=4
print(tests,"tests,",cancelled,"cancellations,",small,"small T,",late,"late failures")
