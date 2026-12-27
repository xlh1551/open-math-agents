"""Independent arithmetic for the cost-five exclusion using exact fractions.

Rebuild the coefficient estimates and terminal lists, compare the rounded
constants to the Lean source, then visit unordered quintuples of labels.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import ceil, isqrt, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions to run this verification")

MILLION = 10**6
N = 8192
L = F(1251,1250)
Q = 2**32
HERE = Path(__file__).parent
lists = (HERE/"CitrusLists.lean").read_text()
prices = (HERE/"CitrusPrices.lean").read_text()


def section(source, name):
    return source.split("def "+name+" ",1)[1].split("\n\n",1)[0]


def numbers(name):
    return [int(x) for x in re.findall(r"\d+",section(lists,name))]


def function(name):
    return {int(p):int(v) for p,v in re.findall(r"\| (\d+) => (\d+)",section(prices,name))}


def prime(q):
    return q > 1 and all(q % j for j in range(2,isqrt(q)+1))


def v2(z):
    return (z & -z).bit_length()-1


def paid(q,S):
    x = q+1
    while x%2 == 0:
        x //= 2
    if x == 1:
        return False
    for s in S:
        while x%s == 0:
            x //= s
    return x == 1


@lru_cache(None)
def coefficient(q,rate):
    if q >= 30000:
        return F(1)
    values = [F(0),2*rate/38-q*(rate-1)]
    for k in (2,8,14,26,32):
        if any(k%p == 0 and p < q for p in (7,13)):
            continue
        r = k*q-1
        if prime(r):
            w = rate**v2(r+1)
            values.append(w*(1+coefficient(r,rate))/k-q*(w-1))
    return F(ceil(MILLION*max(values)),MILLION)


def Y(q,rate):
    return (q-coefficient(q,rate))/(q+1)


def B(q):
    return F(min(MILLION,MILLION*L**v2(q+1)*Y(q,L)//1),MILLION)


def A(q):
    return min(F(1),Y(q,F(1))/B(q))


def support(t):
    return (11,17,19,t,79)


def verify_lists():
    union = set()
    for t,name in [(41,"citFortyOne"),(53,"citFiftyThree")]:
        Z = [q for q in range(7,N,6) if prime(q) and paid(q,support(t))]
        assert Z == numbers(name)
        base = prod(B(q) for q in Z)
        assert base >= F(906300,MILLION)
        print("support",t,"small paid terminals",len(Z),"product in millionths rounded down",base*MILLION//1)
        union.update(Z)
    assert sorted(union) == numbers("citList")
    values = numbers("citData")
    assert list(zip(values[::2],values[1::2])) == [
        (q,B(q)*MILLION) for q in sorted(union) if B(q)<1]
    return union


def verify_prices(Z):
    first, later, witness = map(function, ("clkFirst","clkLater","clkWitness"))
    assert set(first) == set(later) == set(witness) == {11,17,19,41,53,79}
    for s in sorted(first):
        scores = [(A(q),q) for q in Z if (q+1)%s == 0]
        scores.extend([(1-F(2,N),0)]*2)
        (u,p),(v,_) = sorted(scores)[:2]
        assert (p,u*MILLION//1,v*MILLION//1) == (witness[s],first[s],later[s])
        print("label",s,"first witness",p,"bounds in millionths",first[s],later[s])
    return first,later


def verify_cost(t,exception,first,later):
    d,j,pair = (15,2,F(31*61,32*62)) if exception else (10,4,F(1))
    free = F(12287,12288)*prod(Y(q,F(1)) for q in (7,31,127,8191) if q!=31 or not exception)
    bound = L**d*(1-F(32,Q))*pair*free*F(906300,MILLION)
    cap = F(2,3)*(1+F(1,2**17))*(1+F(1,11**j))*(1+F(1,17**4))**4
    gaps = []
    rejected = 0
    for row in combinations_with_replacement(support(t),5):
        M = prod(row)
        m = M.bit_length()
        if 2*2**m >= 3*M:
            rejected += 1
            continue
        weight = prod(F(later[s] if s in row[:i] else first[s],MILLION) for i,s in enumerate(row))
        lower = bound*weight/L**m
        assert lower > cap
        gaps.append((lower-cap,M,m,row))
    assert len(gaps)+rejected == 126 and len(gaps) == (78 if t==41 else 73)
    gap,M,m,row = min(gaps)
    print("support",t,"exception",exception,"preliminary rejections",rejected,
          "strict comparisons",len(gaps),"closest",row,"M",M,"m",m,
          "gap in billionths rounded down",gap*10**9//1)


if __name__ == "__main__":
    first,later = verify_prices(verify_lists())
    for t in (41,53):
        for flag in (False,True):
            verify_cost(t,flag,first,later)
