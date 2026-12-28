"""Check the threshold list, denominator boundary and strict price test."""
from ast import literal_eval
from fractions import Fraction as Q
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions required')

source = Path(__file__).with_name('Olive53Tier.lean').read_text()
levels = literal_eval(source.split('def olvLevels :')[1].split(':=')[1].split('theorem')[0].strip())
assert [k for k,H in levels] == list(range(15,7,-1))
delta = 2**500
eps = Q(delta+1,delta)

def compare(L,R,c,k,u,v):
    assert c<=L+1 and k+1<=R and u>0
    left = Q(L+1-c,L+1)*Q(R-k-1,R)
    right = Q(v,u)*eps
    integer = (L+1)*R*v*(delta+1) < (L+1-c)*(R-k-1)*u*delta
    assert integer == (left>right)
    assert left <= Q(L,L+1)**c * Q(R,R+1)**(k+1)
    return integer

def reduce(u,v):
    g = gcd(u,v)
    a,b = u//g,v//g
    assert a>0 and Q(b,a)==Q(v,u) and Q(v,u).denominator==a
    return a,b

def check():
    for k,H in levels:
        assert (5+k)**16<=2**70
        assert (70+16*H)*2**k<=16*1564160<(70+16*(H+1))*2**k
        tests = equalities = 0
        for u in (1,2,3,2**H-1,2**H,2**H+1):
            for j in (0,k-1,k,k+1,k+2,k+7,61):
                shift = max(0,j-k)
                exponent = 0 if not shift else min(120,max(0,H-max(1,(u-1).bit_length()))//shift)
                R = 2**exponent
                fits = u*R**shift<=2**H
                assert fits == (u<=2**H)
                if u>1 and fits and shift and exponent<120:
                    assert u*(2*R)**shift > 2**H
                tests += 1
        for L in (0,k,19,22000,58000):
            for R in (k+1,k+2,22000,2**120):
                for c in sorted({0,1,min(7,L+1),min(51,L+1)}):
                    u,v = reduce((L+1)*R*(delta+1),(L+1-c)*(R-k-1)*delta)
                    assert not compare(L,R,c,k,u,v)
                    assert not compare(L,R,c,k,u,v+1)
                    if v:
                        assert compare(L,R,c,k,u,v-1)
                    equalities += 1
        print('k',k,'H',H,'power checks',tests,'price boundaries',equalities)
    n = 0
    for x,y in [(1,1),(37,38),(37*73,38*74),(127,128)]:
        for a,d in [(0,1),(1,1),(121,128),(3**67,2**109)]:
            u,v = reduce(x*d,y*a)
            assert Q(v,u)==Q(a,d)/Q(x,y)
            for p in (37,79,127,22003,2**28+3):
                m,w = reduce(u*p,v*(p+1))
                assert Q(w,m)==Q(a,d)/(Q(x,y)*Q(p,p+1))
                n += 1
    print('Exact continuation updates',n)

if __name__ == '__main__':
    check()
