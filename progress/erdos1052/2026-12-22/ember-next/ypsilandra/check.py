"""Evaluate the integer identity for signed inputs and the residue implication for positive powers."""
from random import Random
rng=Random(643)

def F(n,x):
    return 6+6*n*x+3*n*(n-1)*x*x+n*(n-1)*(n-2)*x**3

def C(n,L,H,T):
    return 6*n**3*(T-1)+6*n*n*L*H+L*(4*L-n)*(4*L-2*n)*H**3-3*n*L*(3*L-n)*H**2

for _ in range(20000):
    n,L,p,X,Y,T=[rng.randrange(-1000,1001) for _ in range(6)]
    x,H=p*X,p*Y
    E,D=6*T-F(L,x),F(n,x)-6+H*F(L,x)
    r0=12*n*n*L
    r1=6*n*L*((L-n)*n*X-(3*L-n)*Y)
    r2=4*L*(2*L-n)*(4*L-n)*Y**2-2*L*n*(L-n)*(7*L-2*n)*X*Y+L*n*n*(L-n)*(2*L-n-3)*X**2
    R=r0+p*r1+p*p*r2
    d2=3*n*(n-1)*X*X+6*L*X*Y
    d3=n*(n-1)*(n-2)*X**3+3*L*(L-1)*Y*X*X
    d4=L*(L-1)*(L-2)*Y*X**3
    assert 12*C(n,L,H,T)==12*n**3*E+R*D-p**4*(R*d4+(r1+p*r2)*d3+r2*d2)

for _ in range(20000):
    n,L=rng.randrange(1,5000),rng.randrange(1,20000)
    p=rng.randrange(2,20000)
    x=p*rng.randrange(-100,101)
    M=p**4
    T=pow(1+x,L,M)
    H=(1-pow(1+x,n,M))*pow(T,-1,M)%M
    assert H%p==0 and (6*pow(1+x,n,M)-F(n,x))%M==0
    assert 12*C(n,L,H,T)%M==0
print("integer identities 20000, residue trials 20000")
