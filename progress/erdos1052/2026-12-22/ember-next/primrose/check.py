"""Independent tests of the state bounds, order and forbidden binary word."""
from math import gcd

if not __debug__:
    raise SystemExit("Run with assertions enabled")

trials=states=large=small=partial=0
for Q in range(3,50,2):
    l=1
    while pow(2,l,Q)!=1:
        l+=1
    for power in [2,3]:
        D=Q**power
        G=gcd(D,2**l-1)
        T=D//G
        if T==1 or T>250:
            continue
        assert pow(2,l*T,D)==1
        m=T.bit_length()
        for xi in [-101,-7,-1,1,3,9,125]:
            if gcd(D,xi)>1:
                continue
            a=abs(xi).bit_length()
            J=a+l*T+m+3
            d=xi*pow(D,-1,2**J)%2**J
            if d==0:
                raise AssertionError()
            zz=[]
            digits=[]
            for k in range(T):
                i=a+l*k
                y=(d-1)>>i
                z,r=divmod(D*(d-(y<<i))-xi,2**i)
                assert r==0 and 0<z<D and gcd(D,z)==1
                assert (D*y+z)%2**(J-i)==0
                assert (2**i*z+xi)%D==0
                zz.append(z)
                digits.append(y%2**m)
                states+=1
            assert len({z%G for z in zz})==1
            assert {z//G for z in zz}==set(range(T))
            assert len(set(digits))==T
            if T>=8:
                assert 2 in {y%8 for y in digits}
                large+=1
            else:
                p=next(i for i in range(2,T+1) if T%i==0)
                assert (2**(l*T)-1)//D>1
                full=a+l*T*p
                dd=xi*pow(D,-1,2**full)%2**full
                assert any((((dd-1)>>(a+l*T*i))+1)%p==0 for i in range(1,p+1))
                small+=1
            trials+=1
            for k in range(1,T+1):
                assert len(set(digits[:k]))==k
                partial+=1
print(trials,"tests,",states,"states,",large,"forbidden words,",small,"small period collisions,",partial,"prefixes")
