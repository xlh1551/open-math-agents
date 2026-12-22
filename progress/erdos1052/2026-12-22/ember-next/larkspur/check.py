"""Test the rational expansion, carry, period and logarithmic estimates."""
from itertools import product
from math import gcd

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def val(n,p):
    assert n>0
    z=0
    while n%p==0:
        z+=1
        n//=p
    return z


def primes(n):
    p=3
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
        p+=2
    if n>1:
        yield n


def totient(n):
    x=n
    for p in primes(n):
        x=x//p*(p-1)
    return x


periods=trials=negative=high=0
for Q in [*range(3,256,2),729,1093,3511]:
    l=totient(Q)
    R=4*Q+4
    for p in primes(Q):
        z=val(2**l-1,p)
        t0=val(2**(p-1)-1,p)
        assert z==t0+val(l,p)
        assert R**z<=2**(2*R-1)
        for n in range(z-1,2*z-1):
            D=Q**(n+1)
            L=l*(D//p**z)
            assert L<=Q**(n+2) and pow(2,L,D)==1 and pow(2,L,p*D)!=1
            periods+=1
        if Q not in (3,9,25,27,45,63,81,125,135,225,729,1093,3511):
            continue
        for P,a,b,t in product([-17,-5,-3,-1,1,3,5,17],[-7,0,4],[-17,1,23],[0,5]):
            if P%p==0 or abs(P)>R:
                continue
            c=P*P*2**t
            f=[1,-a]
            while len(f)<=2*z+8:
                i=len(f)-2
                f.append(-a*f[-1]-b*Q*f[-2]+c*sum(f[j]*f[i-j] for j in range(i+1)))
            assert any(f[i]%p for i in range(z-1,2*z-1))
            for n in {z-1,2*z-2,2*z+3}:
                w=13
                X=2**w
                Z=X**n
                M=X*Z
                D=Q**(n+1)
                H=sum(f[i]*Q**(n-i)*X**i for i in range(n+1))
                size=sum(abs(f[i])*Q**(n-i) for i in range(n+1))
                assert size<=(n+1)*R**(3*n)
                assert abs(P)*size+D<=R**(3*n+3)
                # Independently solve qd = 1 + 2^t X^2 d^2 at the required precision.
                q=(Q+a*X+b*X*X)*pow(P,-1,M)%M
                inv=pow(q,-1,M)
                d=0
                for _ in range(n+1):
                    d=(1+(2**t)*X**2*d**2)*inv%M
                assert (q*d-1-(2**t)*X**2*d**2)%M==0
                assert (D*d-P*H)%M==0
                y,r=divmod(d-1,Z)
                delta,rem=divmod(P*H-D*(r+1),Z)
                assert rem==0 and abs(delta)<=abs(P)*size+D
                assert (D*y-delta)%X==0 and (delta-P*f[n])%p==0
                negative+=delta<0
                trials+=1
                high+=z>1
print(periods,"periods,",trials,"expansions,",negative,"negative carries,",high,"higher valuations")
