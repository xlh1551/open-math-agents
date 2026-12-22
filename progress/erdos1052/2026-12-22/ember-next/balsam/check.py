"""Test the scaled identity and the integer square bound independently."""
from itertools import product
stats=[0,0]
for l in range(3):
    for j in range(2,7):
        for q,D,W,B in product((1,3,7),range(1,11),(1,3,5),range(-7,8)):
            C=2**j*q-2**l*D**2-q*D
            X=W*D-B
            fX=2**l*X**2+W*q*X+W**2*C
            root=2**(l+1)*D+q
            assert B*W*root-(2**j*(W**2*q)-fX)==2**l*B**2
            assert root**2==q**2-4*2**l*C+2**(j+l+2)*q
            stats[0]+=1
for a in range(8):
    for y in range(-80,81):
        for m in range(-80,81):
            Y,M=y<<a,m<<a
            if Y*Y!=M*M and abs(Y-M)<abs(Y):
                assert (1<<a)*abs(Y)<=abs(Y*Y-M*M)
                stats[1]+=1
print(stats)
