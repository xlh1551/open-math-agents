"""Check rounding, the ratio conversion and the lower branch."""
from random import Random
rng=Random(392181)
count=0
for Q in range(1,161):
    for n in range(320):
        assert 2**(n//Q)*Q**n<=(Q+1)**n
        count+=1
for a,b,P,Q in [(3,2,3,1),(9,5,7,2)]:
    for n in range(1000):
        assert 2**(a*n//b)*Q**n<=P**n
        count+=1
print('power comparisons',count)
for _ in range(20000):
    u=rng.randrange(7,10000)
    e=2*rng.randrange(112*u,10000*u)+u
    j=(e-u)//2
    k=rng.randrange(5,140)
    K=2**k
    q=rng.randrange(1,K)
    Q=(K-1)//(K-q)
    assert (Q+1)*q<=Q*K and Q*(K-q)<K
    m=j//u-1
    assert 6*e<12*u*m+30*u
    E=12*u*(1+m//Q)+1
    assert 5*e<Q*E and 5*e*(K-q)<K*E
    X=2**rng.randrange(4,130)
    D=rng.randrange(X,17*X//16)
    z=K*D**2//(4*X**2)+1
    assert 3*z<=K and (k<9 or 7*z<=2*K)
    for a,b in [(3,2),(9,5)]:
        assert 6*a*e<12*b*u*(a*m//b)+(30*a+12*(b-1))*u
print('rounding and branch trials',20000)
