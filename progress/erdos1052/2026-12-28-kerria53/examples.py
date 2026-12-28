"""Conditional integer and rational search on two specified assignments.
The hypotheses and the limits of this numerical check are in README.md.
Every unresolved terminal raises an error. No coverage claim for other inputs.
"""
from fractions import Fraction as F
from math import prod, isqrt
from collections import Counter
from functools import lru_cache
if not __debug__: raise RuntimeError('Enable assertions')

cases=[
    ((0,2,4,2,4),{7,127,8191,37,157,151,271,631,1087,2887,3391,10111,13567}),
    ((0,4,3,3,2),{7,31,127,8191,67,157,211,151,271,607,1087,4027,3391,10111})]
S=(11,17,19,53,79)
cuts={11:759,12:377,13:186,14:91,15:43}

def run(low,cutoff):
    def price(q):return F(q,q+1)
    h,excluded=cases[0 if low else 1]
    a=price(cutoff)
    b=price(2**21)
    assert cutoff==58000 and sum(h)==12
    M=prod(s**e for s,e in zip(S,h))
    m=M.bit_length()
    U=F(M,2**m)
    if low: U*=F(122,121)/price(31)/price(61)
    hi=U*(1+F(1,2**500))
    budget=m-5-6*int(low)
    # Factor shifts with a sieve. Only distinct permitted ordinary children can be used.
    sp=list(range(cutoff+1))
    for p in range(2,isqrt(cutoff)+1):
        if sp[p]!=p: continue
        for x in range(p*p,cutoff+1,p):
            if sp[x]==x:sp[x]=p
    items=[]
    seen=set()
    for q in range(7,cutoff,6):
        if sp[q]!=q or q in S or q in excluded or q in {13,31,61,103}:continue
        if low and q%11==10 and q not in (43,373):continue
        factors=Counter()
        x=q+1
        while x>1:
            factors[sp[x]]+=1
            x//=sp[x]
        c=factors.pop(2)
        for s in S:factors.pop(s,None)
        if all(p in seen and e==1 for p,e in factors.items()):
            items.append((q,c,frozenset(factors)))
            seen.add(q)
    # Spend exactly the spare budget on dummy primes at the cutoff in the relaxation.
    @lru_cache(None)
    def best(i,d):
        if i==len(items): return a**d
        q,c,_=items[i]
        if c>d:return best(i+1,d)
        return min(best(i+1,d),price(q)*best(i+1,d-c))
    @lru_cache(None)
    def limit(i,d):return hi/(b**10*best(i,d))
    @lru_cache(None)
    def floor(d,k,t):
        return a**(d-k)*price(2**t)**k
    tally=[0]*3
    visits=Counter()
    def extend(j,lower,r,selected):
        D=(U/r).denominator
        bits=(D-1).bit_length()
        visits[('nodes',j)]+=1
        if j<=12 or bits>377:
            if bits<=377: return
            visits['unresolved']+=1
            return
        # For this prefix kdn_large gives 13 primes >= B, using h=377 and k=12.
        t=(377-bits)//(j-12)
        assert D*(1<<t)**(j-12) <= 2**377
        if bits+t*(j-12)>377:
            visits['misscap']+=1
            return
        B=1<<t
        if B<lower or r*(B-j)<=hi*B:
            visits['unresolved']+=1
            return
        c=j-13
        if not c:return
        # Some least remaining p is below B, and at least 13 others are >=B.
        lo=max(lower,int(U/(r-U))+1)
        # Bernoulli bounds replace both powers by linear expressions.
        # With c slots below B, p/(p+1) raised to c is at least 1-c/(p+1).
        rem=hi*B/(r*(B-13))
        upper=min(B-1,int(c/(1-rem))-1)
        if upper<lo:
            visits[('empty',j)]+=1
            return
        if c==1:
            visits[('nonempty',j)]+=1
        if upper>10**10:
            visits['unresolved']+=1
            return
        # Relax to arbitrary products of S and the previously selected outside primes.
        # No primality check or residue check on p and no multiplicity caps on odd factors.
        allowed=sorted(set(selected)|set(S))
        def enum(x,start):
            if x-1>=lo:
                visits[('candidates',j)]+=1
                yield x-1
            for idx in range(start,len(allowed)):
                q=allowed[idx]
                if x*q>upper+1:break
                yield from enum(x*q,idx)
        for cost in range(1,c+1):
            for p in enum(2**cost,0):
                extend(j-cost,p+1,r*price(p),selected|{p})
    # At a leaf r is the selected product. Use kdn_large and kdn_floor
    # first at 2^21, then with a cutoff depending on the reduced denominator.
    def visit(i,j,r,available,allx):
        if r<=U or limit(i,j-10)<r:return
        if i<len(items):
            q,c,needed=items[i]
            if j>=10+c and needed<=available:
                visit(i+1,j-c,r*price(q),(available-needed)|{q},allx|{q})
            visit(i+1,j,r,available,allx)
            return
        tally[0]+=1
        D=(U/r).denominator
        rem=10
        for k,hmax in cuts.items():
            if rem>j or D*2**(21*(j-rem))>2**hmax:break
            rem=k+1
        if rem>j or r*floor(j,rem,21)>hi:return
        tally[1]+=1
        bits=(D-1).bit_length()
        for k,hmax in cuts.items():
            if bits>hmax: continue
            if j<=k:return
            t=(hmax-bits)//(j-k)
            if 2**t>=cutoff and r*floor(j,k+1,t)>hi:return
        tally[2]+=1
        extend(j,cutoff,r,allx)

    visit(0,budget,F(1),frozenset(),frozenset())
    print('low' if low else 'high',cutoff,'rows',len(items),'baseline / fixed / variable',tally)
    assert visits['unresolved']==visits['misscap']==0
    if low:
        assert tally==[25,0,0] and not visits
    else:
        assert tally==[22607,446,150]
        assert visits['empty',14]==visits['nodes',14]==2693
        assert visits['candidates',15]+visits['candidates',16]==4520
    for key in sorted(visits):
        print(*key,visits[key])
    print('Unresolved continuations',visits['unresolved'])

for low in (True,False):
    run(low,58000)
