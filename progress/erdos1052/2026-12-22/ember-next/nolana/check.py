"""Independent coefficient recurrence and divisibility checks."""
from itertools import product
from math import gcd

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def coeffs(alpha,theta,gamma,n):
    b=[1,-alpha]
    for j in range(n-1):
        m=sum(b[k]*b[j-k] for k in range(j+1))
        b.append(-alpha*b[-1]-theta*b[-2]+gamma*m)
    return b

trials=weighted=terms=late=0
example=None
for a,theta,gamma in product(range(-4,5),range(-6,7),range(-3,4)):
    b=coeffs(a,theta,gamma,28)
    M=[sum(b[k]*b[j-k] for k in range(j+1)) for j in range(29)]
    for n in range(2,29):
        assert (n+4)*M[n]==-(n+1)*a*M[n-1]-(n-2)*theta*M[n-2]+4*(n+1)*b[n]
        weighted+=1
    for n in range(4,29):
        assert (n+2)*b[n]==-(2*n+1)*a*b[n-1]-(n-1)*(a*a+2*theta-4*gamma)*b[n-2]-(2*n-5)*a*theta*b[n-3]-(n-4)*theta**2*b[n-4]
        terms+=1
for Q in range(3,128,2):
    l=1
    while pow(2,l,Q)!=1:
        l+=1
    for P,a,beta,t in product([-5,1,3],[-7,0,1,4,15],[-9,0,17],[0,3]):
        if gcd(Q,P)!=1:
            continue
        L=(2**l-1)*P
        b=coeffs(a,beta*Q,P**2*2**t,2*l-2)
        n=next(i for i,x in enumerate(b) if L*x%Q**(i+1))
        D=Q**(n+1)
        assert 1<=n<=2*l-2
        assert L*Q**2*(n+2)*b[n]%D==0
        if L*Q*(n+2)*b[n]%D and not example:
            example=(Q,l,P,a,beta,t,n,b[n])
        trials+=1
        late+=n>=4
for l in [54,108,162,324,486]:
    for P,a,beta,t in product([-5,1,7],[-7,0,1,3],[-9,0,17],[0,3]):
        Q=3
        L=(2**l-1)*P
        b=coeffs(a,beta*Q,P**2*2**t,22)
        n=next(i for i,x in enumerate(b) if L*x%Q**(i+1))
        D=Q**(n+1)
        assert 4<=n<=2*l-2
        assert L*Q**2*(n+2)*b[n]%D==0
        trials+=1
        late+=1
print(weighted,"moment checks,",terms,"recurrences,",trials,"first failures,",late,"at index four or later")
print("Single-Q counterexample",example)
