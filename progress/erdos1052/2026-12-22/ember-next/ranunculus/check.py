"""Integer verification of both threshold conversions and the signed bounds."""
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def log(x):
    return x.bit_length()-1


def ceilroot4(x):
    return 1+isqrt(isqrt(x-1))


positive=boxes=signed=0
for A in list(range(1,201,2))+[2**i-1 for i in range(9,301)]:
    R=12*A
    limit=2**44*R**7
    s=ceilroot4(limit)
    assert (s-1)**4<limit<=s**4
    assert 16888+295*(log(R)+1)<=18363+295*log(A)
    if A>1:
        for c in range(1,20):
            for k in [1,max(1,(5*A-1)//c)]:
                if c*k<5*A:
                    assert R>=16 and 2*k<=R and 4*abs(3*A-c*k)<R
                    positive+=1
for b in list(range(3,50))+[64,128,256,512]:
    k=17*2**b//16
    for L in list(range(17))+[32,256,1024]:
        R=6*2**(b+L)
        assert 2*k<=R and 2**L<=R
        assert 16888+295*(log(R)+1)==17773+295*(b+L)
        s=ceilroot4(2**44*R**7)-1
        assert 4*log(s)<63+7*(b+L)
        boxes+=1
        for A in {1,2**L-1,2**L}:
            for c in [-2**L,-1,0,1,2**L]:
                assert 4*abs(3*A-c*k)<R
                signed+=1
A=129
s=ceilroot4(2**44*(12*A)**7)
print(positive,"positive products,",boxes,"boxes,",signed,"signed corners")
print("A=129 polynomial threshold for s",s,"old exponent of 2",256*A)
