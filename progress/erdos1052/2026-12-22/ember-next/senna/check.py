"""Test nonvanishing intervals and the square divisibility with exact integers."""
from math import gcd
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def coeffs(alpha,theta,gamma,n):
    b=[1,-alpha]
    for j in range(n-1):
        m=sum(b[k]*b[j-k] for k in range(j+1))
        b.append(-alpha*b[-1]-theta*b[-2]+gamma*m)
    return b


count=trials=late=0
for p in [3,5,7,11,13,17,19,23,29,31]:
    for x in range(1,p):
        for g in range(1,p):
            b=coeffs(x,-2*p,g,59)
            for m in range(1,31):
                assert any(t%p for t in b[m:2*m])
                count+=1

for Q in range(3,128,2):
    h=1
    while pow(2,h,Q)!=1:
        h+=1
    for k,P,a,j in product([1,3,9,27,125],[-5,1,3],[-7,1,4,15],[-9,0,17]):
        if gcd(Q,P*a)>1:
            continue
        l=h*k
        L=2**l-1
        b=coeffs(a,j*Q,P*P*8,24)
        n=next(i for i,x in enumerate(b) if L*P*x%Q**(i+1))
        N=Q**(n+1)
        assert L**2%N==0
        delta=P*sum(x*Q**(n-i)*2**(i*14) for i,x in enumerate(b[:n+1]))
        D=N//gcd(N,delta)
        T=D//gcd(D,L)
        assert T>1 and L%T==0
        assert pow(2,l*T,D)==1
        assert (n+1)*(Q.bit_length()-1)<=2*l
        trials+=1
        late+=n>=4
print(count,"nonvanishing intervals,",trials,"square divisibilities,",late,"late failures")
