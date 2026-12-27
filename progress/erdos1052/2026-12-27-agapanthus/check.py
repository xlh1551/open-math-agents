"""Agapanthus finite certificate generator. No admissible Data is asserted."""
from collections import Counter
from pathlib import Path
import re

if not __debug__:
    raise SystemExit('Enable assertions.')
from math import gcd,isqrt

def primes():
    n=3
    while True:
        if all(n%d for d in range(3,isqrt(n)+1,2)):
            yield n
        n+=2

def greedy(y):
    remaining=set(range(y))
    factors=[0]*y
    P,N=1,0
    for p in primes():
        if not remaining:
            break
        counts=Counter(i%p for i in remaining if (13+16*i)%p)
        if p==3:
            a=0
        elif counts:
            a=max(counts,key=lambda a:(counts[a],-a))
        else:
            continue
        # A center 16*N+1 must be nonzero modulo p and 1 modulo 3.
        target=(3+4*a)*pow(4,-1,p)%p
        N+=P*((target-N)*pow(P,-1,p)%p)
        P*=p
        for i in sorted(remaining):
            if i%p==a:
                factors[i]=p
                remaining.remove(i)
    return 4*N-3,P,factors

def proth(H,P):
    r=P.bit_length()+11
    z=((H+3)//4)*pow(2**(r-4),-1,P)%P
    while z<2**r:
        E=1+(z<<r)
        if pow(2,E-1,E)==1:
            for a in range(3,100,2):
                if pow(a,(E-1)//2,E)==E-1:
                    return E,z,r,a
        z+=P
    raise AssertionError

def verify(H,P,ps):
    E0=4*H+13
    assert len(ps)==512 and len(set(ps))==73 and max(ps)==373
    assert P.bit_length()==500 and H%4==1 and H>=4*len(ps)
    assert E0>=13*8205+160+8206 and E0<16*P<2**504
    assert gcd(E0,16*P)==1
    for i,p in enumerate(ps):
        assert 1<p<H-4*i and (H-4*i)%p==0 and (4*P)%p==0
    E,z,r,a=proth(H,P)
    k,rem=divmod(E-E0,16*P)
    assert rem==0 and 0<k<2**520 and E%6==1 and E%5
    assert 2**1015+1024<=E<2**1016 and (r,a)==(511,7)
    # Every prime divisor of E has 2^r dividing its predecessor.
    assert E==1+z*2**r and E<(2**r)**2
    assert pow(a,z*2**(r-1),E)==E-1
    table = Path("AgapanthusTable.lean").read_text()
    prime = Path("AgapanthusPrime.lean").read_text()
    for key, number in [('agpH',H),('agpP',P),('agpIndex',k),('agpE',E),('agpZ',z)]:
        assert f"def {key} : ℕ := {number}\n" in table+prime
    entries = re.search(r'agpList : List ℕ :=\s*\[([0-9,\s]+)\]',table)[1]
    assert ps == list(map(int,entries.split(',')))
    for b in [520,6693]:
        last = E0 + 16*P*((1<<b)-1)
        assert last < 2**(b+504) and 1024 < 16*P
        print("First 2^%d intervals have centers below 2^%d" % (b,b+504))
    print("Period bits", (16*P).bit_length(), "prime center bits", E.bit_length())
    for j in (0,1,2,k,2**520-1,2**520,2**3072):
        U=H+4*P*j
        top=4*U+13
        assert all(1<p<U-4*i and (U-4*i)%p==0 for i,p in enumerate(ps))
        for shift in range(8206):
            e=top-shift
            T=8205-shift
            assert 13*T+160<=e and 4*U+T==e+16*len(ps) and e+1<4*U+16
            assert T+shift==8205
            s=e.bit_length()-1
            if shift<=1024 and j<2**520:
                assert T>=7181>=7*s+20
            if shift<=85 and j==k:
                assert T>=8*s
    print('Checked 512 candidate heights, 73 distinct factors and 57442 endpoint cases.')

if __name__=='__main__':
    verify(*greedy(512))
