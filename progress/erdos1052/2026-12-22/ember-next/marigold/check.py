"""Arithmetic tests for reduction and scaling on synthetic odd exponents."""
from math import gcd
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

cases=negative=common=integral=nonintegral=positive_small=0
for A,s,gap,c in product([1,3,5,7,15,33,63,127,129,225,511,801,1025,4095],
                          [36,37,63,84,117],[3,5,7,8,9,11,13],[-15,-3,-1,1,3,5,17]):
    u=s+gap
    if u%2==0:
        continue
    B=2**u
    V=2**((u+3)//2)
    w=s//2
    t=u-2*w
    b=A+(-c*pow(2**s,-1,A))%A
    e,rem=divmod(b*2**s+c,A)
    assert rem==0 and e%2
    if e.bit_length()!=s+1:
        continue
    X=V if e%8 in (1,7) else -V
    k=(3+B-X)//e
    k-=k%2
    q=3+B-X-e*k
    if q*256>=B:
        continue
    cases+=1
    negative+=c<0
    assert 0<q and q%2==1 and B<2*e*k and 2**t<8*k
    if 0<c and c*k<5*A:
        R=16*A
        positive_small+=1
    else:
        R=16*(A+1+(abs(c)+1)*2**(gap+1))
    Q0=3*A-c*k
    assert Q0%2 and 4*abs(Q0)<R and 2*k<=R
    g=gcd(A,Q0)
    Q=abs(Q0)//g
    P=(1 if Q0>0 else -1)*(A//g)
    common+=g>1
    assert gcd(P,Q)==1 and P%2 and Q%2 and (P*(q+X)-Q)%2**s==0
    if Q==1:
        integral+=1
        assert Q0*P==A
    else:
        nonintegral+=1
        alpha,lo=divmod(-P*X,2**w)
        beta,hi=divmod(P*(q+X)-Q,2**(2*w))
        assert lo==hi==0
        assert P*q==Q+alpha*2**w+beta*2**(2*w)
        assert abs(alpha)<=R**2 and abs(beta*Q)<=R**4 and P*P*2**t<=R**4
print(cases,"cases,",negative,"negative offsets,",common,"reductions,",integral,
      "integral ratios,",nonintegral,"nonintegral ratios,",positive_small,"small positive products")
