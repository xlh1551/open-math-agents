"""Exhaustive residue checks and the small interval beyond Cassia."""
from math import isqrt
from collections import Counter
from itertools import islice, count

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def prime(x):
    return x>=2 and all(x%p for p in range(2,isqrt(x)+1))

def first(e):
    r=e%16
    if r==1:
        return 33
    if r==3 and e%240 not in {163,211}:
        return 19
    return r+16 if r%3==2 else r

def by_height(e):
    for g in count(3):
        h=(e+4-g)//4
        if 4*h!=e+4-g or h%4!=1 or h%3==0:
            continue
        if g==3 and e%240 not in {163,211}:
            continue
        yield g

def residues():
    limits=Counter()
    frontier=[]
    for e in range(2400001,2400241,6):
        gaps=list(islice(by_height(e),24))
        assert gaps[0]==first(e)
        for i,g in enumerate(gaps[:-2]):
            assert gaps[i+1]==g+(32 if g%3==1 else 16)
            assert gaps[i+2]==g+48
        if e%5==0:
            continue
        limits[max(19,12+first(e))]+=1
        if first(e) in (3,7) and e%80!=23:
            frontier.append(e%240)
    assert frontier==[7,151,163,199,211]
    assert sum(limits.values())==32
    print("Cutoff exponents by residue count",sorted(limits.items()))
    print("Residues left below 2^21",frontier)

def examples():
    samples=[]
    for base,cond,gaps,divs in [
            (23,[(11,2),(13,12)],[7,39,55,87],[5,11,13]),
            (49,[(7,3)],[33,49,81],[5,7])]:
        e=next(x for x in count(524288) if x%6==1 and x%80==base and
               all(x%p==r for p,r in cond) and prime(x))
        assert list(islice(by_height(e),len(gaps)))==gaps
        for g,p in zip(gaps,divs):
            assert (e+4-g)%(4*p)==0 and (e+4-g)//4>p
        samples.append((e,[g+12 for g in gaps[1:]]))
    print("Prime examples and successive cutoffs",samples)

def boundary():
    rows=[]
    for e in range(524288,524600):
        if e%6!=1:
            continue
        g=next(by_height(e))
        if g>e.bit_length()-1-12:
            continue
        h=(e+4-g)//4
        rows.append((e,h))
    assert [e for e,_ in rows]==[524311,524323,524359,524371,524407,
                                524455,524503,524551,524563,524599]
    for (e,h),p in zip(rows,[23,19,7,337,-29,-5,5,71,199]):
        if p>0:
            assert h%p==0 and 1<p<h
        else:
            assert e%(-p)==0 and (-p)%3==2
    e,h=rows[-1]
    assert (e,h)==(524599,131149) and prime(e) and prime(h)
    print("Nine exclusions, next candidate",e,h)

if __name__=='__main__':
    residues()
    examples()
    boundary()
