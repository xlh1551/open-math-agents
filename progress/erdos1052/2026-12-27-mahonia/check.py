"""Cross-check the weight table, affine counts and exponents with integer arithmetic.

The congruence inputs are synthetic. This does not test existence of any Data.
"""
from pathlib import Path
import re
from math import gcd
from random import Random

# Use D=A+1, M=2^u, V=2^((u+3)/2). q is an odd mock quotient modulo 2^R.
# Return (offset, coefficient, target, signed slope, constant, quotient).
def rows(R,u,A):
    B=1<<R
    M=1<<u
    V=1<<((u+3)//2)
    D=A+1
    inv=pow(D,-1,B)
    low=M*D**2+1
    high=D**2+M
    x=(M+3)*D
    y=V*D+low
    yield x,15*D,y,15,M+3,(low*inv)%B
    yield y,15*D,x,-15,M+3,(low*inv)%B
    yield (1+3*M)*D,15*D,V*D+high,15,1+3*M,(high*inv)%B

def solve(R,u,A,L):
    B=1<<R
    V=1<<((u+3)//2)
    for x,b,y,s,g,q in rows(R,u,A):
        # Independently solve in r via q and the signed equation.
        by_q=set()
        for c in range(1,1<<L):
            d=gcd(c,B)
            if (V+q-g)%d:
                continue
            first=((V+q-g)//d*pow(s*c//d,-1,B//d))%(B//d)
            by_q.update(r for r in range(first,B,B//d) if r&1)
        brute={r for r in range(1,B,2) if any((x+b*r*c-y)%B==0 for c in range(1,1<<L))}
        assert by_q==brute and len(brute)<=1<<(L-1)
        yield len(brute)

def check_weights():
    src=Path(__file__).with_name("MahoniaPrior.lean").read_text()
    packed=int(re.search(r"def mhnPrior_quillPacked : ℕ := (0x[0-9A-Fa-f]+)",src)[1],16)
    w=[(packed>>(9*z))&511 for z in range(17017)]
    assert packed>>(9*17017)==0
    assert sum(w)==776057
    units=0
    for z in range(17017):
        if gcd(z,17017)==1:
            units+=1
            f=(pow(2,-1,17017)*z+1)%17017
            g=(pow(16,-1,17017)*z)%17017
            assert w[z]>=5
            assert 33*40**3*w[f]+33**4*w[g]<=40**4*w[z]
    print("weights",len(w),"units",units,"total",sum(w))

def checks():
    check_weights()
    samples=0
    largest=0
    for R in range(2,9):
        for u in (3,5,7,9,23,25,27):
            for A in range(0,1<<R,8):
                for L in range(1,min(R,4)+1):
                    caps=list(solve(R,u,A,L))
                    samples+=len(caps)
                    largest=max(largest,*caps)
    print("small direct affine fibers",samples,"largest",largest)
    rng=Random(20261227)
    checks=0
    for R in range(23,181):
        for u in sorted({23,25,27,R|1,(7*R//5-1)|1}):
            B=1<<R
            V=1<<((u+3)//2)
            M=1<<u
            for j in range(8):
                A=rng.randrange(0,B,8)
                p=rng.getrandbits(R+40)|1
                for x,b,y,s,g,q in rows(R,u,A):
                    c=((V+q-g)*pow(s*p,-1,B))%B
                    assert (x+b*(p%B)*c-y)%B==0
                    assert (g+s*p*c-V-q)%B==0
                    if R<=u:
                        assert q==(pow(A+1,-1,B) if g==M+3 else A+1)
                    checks+=1
    print("synthetic quadratic congruence tests",checks)
    assert 40**18<=2**5*33**18
    assert 6*776057+2**17<=2**23
    for R in range(1,1501):
        for W,exponent in ((R,13+(7*R+8)//9),(7*R//5,13+(44*R+44)//45)):
            K=max(0,W-21)//2
            assert K+1<=R<=2*K+32
            assert W<=2*K+22 and (K==0 or 2*K+21<=W)
            assert 1<<(2*K+34)>=2*R+W
            if K:
                u=21+2*K
                assert (15*(1<<(K+1)))**2>1<<(u-12)
            # 2(1+...+2^(K-1)) total bound per sign and low word
            cap=2*((1<<K)-1)
            q=(776057*40**R)//33**R
            E=3*cap*q+(1<<(K+17))
            general=23+K+(5*R+17)//18
            assert E<=1<<general
            assert min(1<<R,1<<general)<=1<<exponent
            if R>=21:
                assert general<=exponent
            b=(2*R//9 if W==R else R//45)-14
            if b>=0:
                assert b+exponent<=R-1
            if R>=128 and W==R:
                assert exponent+14<=R-1
            if R>=256 and W==R:
                assert exponent+42<=R-1
            if R in (64,128,256,512,1024):
                print("R W",R,W,"upper exponents from direct count and theorem",E.bit_length(),exponent)
    print("width and exponent inequalities pass through R=1500")
if __name__=="__main__":
    checks()
