"""Independent arithmetic checks for Woodruff. These tests are auxiliary."""
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions")

def path(labels, costs, e, p, M, sign):
    d = labels[-1]
    assert len(labels) == len(set(labels)) == len(costs)
    assert all(x > 1 and x % 3 == 1 for x in labels)
    assert all(c > 0 for c in costs)
    assert all(y+1 == x*2**c for x,y,c in zip([1]+labels, labels, costs))
    assert e%2 == 1 and e%p == 0 and p > 1
    U = 2**(e//p)+1
    total = 2**e + 1
    assert total%d == 0 and total%U == 0
    assert d%U and (total//d)%U
    assert 0 < M <= e**8 and 16*((M-1).bit_length())**2 <= e
    assert ((M*d)%U == 0) == (sign == -1)
    assert ((M*(total//d))%U == 0) == (sign == 1)
    assert 4*costs[0] + e.bit_length()-1 <= e+15
    print("Scaled case, sign, e, p, d, M", sign,e,p,d,M)

assert 121 == 11**2
path([31,61,121],[5,1,1],165,33,3,-1)
assert 6291457 == 347*18131 and all(313649%i for i in range(2,7))
path([6*2**i+1 for i in range(21)], [3]+[1]*20,313649,7,347,1)

count = 0
for p in range(3,52,2):
    L = 9*((p+5)//4)*p
    K = 4*L+1
    for G in [3,4,5,7,19,128,10*L,10*L+1,10**5]:
        e = K*(3*K+1)*G
        u = isqrt(2*e*G-1)
        w = max(10*L,G+8,u)
        ell = isqrt(e//16)
        assert e >= 9*K*K and 12*K*ell <= e
        assert 5*e > 6*K*w and e > K*(w+2*ell)
        count += 1
for s in range(18,4097):
    e = max(2**s,423801)
    assert e.bit_length() == s+1 and 16*(8*(s+1))**2 <= e
print("Coefficient boundaries and binary logarithm bins",count,4097-18)

count = 0
for p in range(3,32,2):
    for v in range(5,20,2):
        total = 2**(p*v)+1
        T = 2**v
        U = T+1
        for u in range(1,10,2):
            H,B,R,n = 2**((p*v+u)//2),2**u,2**((v+u)//2),p//2
            for sign,d in [(-1,U//3),(1,3*(total//U))]:
                P = B
                Y = total//d-H
                q = Y+P*d-H
                x = 2*Y-q
                assert H == R*T**n and total%d == 0
                assert 2*P*d+x == 2*H+q
                for M in [3,9,21]:
                    z,b,r,a = sign*M*x,M*M*B,M*R,M*q
                    assert r*r == b*T and z*z+4*b == 4*a*r*T**n+a*a
                    assert (z+a+2*r*T**n)%U == 0
                    count += 1
print("Scaled signed identities over integers",count)
