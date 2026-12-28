"""Independently enumerate the solutions of the primary finite price inequalities.
Inputs are literal coefficients only. This does not prove transfer from a forest.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import prod, isqrt
import json, gzip
if not __debug__:raise RuntimeError('Enable assertions')
path=Path(__file__).parent
tables=json.loads((path/'cost12-tables.json').read_text())
expected=json.loads(gzip.decompress((path/'cost12-primary14.json.gz').read_bytes()))
S=(11,17,19,53,79)
base=10**6
pays=[F(base+t,base) for t in tables['primary']]
coeff=dict(tables['coefficients'])
def binprice(p):return F(p*base-coeff.get(p,base),(p+1)*base)
def charge(v):return prod(a**j for a,j in zip(pays,v))
# Build all smooth shifts up to 10^6 by multiplying odd parts first.
def powers(i,odd,vector):
    if i==5:
        yield odd,vector
    else:
        e=0
        while 2*odd<=base:
            yield from powers(i+1,odd,vector+(e,))
            odd*=S[i]
            e+=1
debit={}
for odd,v in powers(0,1,()):
    if not any(v):continue
    x=2*odd
    while x<=base:
        p=x-1
        if p%6==1 and all(p%d for d in range(2,isqrt(p)+1)):
            debit[p]=v
        x*=2
# Beyond this limit the smallest premium absorbs the maximal possible discount.
assert F(base-1,base+1)*min(pays)>1
credit={p:binprice(p)*charge(v) for p,v in debit.items()}
selected={p for p,x in credit.items() if x<1}
assert selected==set(tables['keys'])
A=F(14001,14000)
# Reproduce allowed ordinary shifts and check the inequalities of the price table.
outside={p:(c,kids,F(a,10**9)) for p,c,kids,a in tables['outside']}
valid=set()
for q in range(7,14000,6):
    if q in S or any(q%i==0 for i in range(2,isqrt(q)+1)):continue
    n=q+1
    c=0
    while n%2==0:n//=2;c+=1
    for p in S:
        while n%p==0:n//=p
    kids=sorted(p for p in valid if n%p==0)
    if prod(kids)!=n:continue
    valid.add(q)
    v,children,w=outside[q]
    assert (v,children)==(c,kids)
    assert 0<w<=min(F(1),F(q,q+1)*A**v)
    if children:
        assert w*prod(A**outside[p][0]*F(p,p+1)/outside[p][2] for p in children)>=1
assert valid==set(outside)
discount={p for p,(_,kids,z) in outside.items() if not kids and z<1}
assert discount==set(tables['discount'])
def vectors(s,d):
    if d==1:
        yield (s,)
    else:
        for a in range(s,-1,-1):
            for t in vectors(s-a,d-1):yield (a,)+t
def pair(x):return x.numerator,x.denominator
for low,reference in zip((True,False),expected):
    free=(7,127,8191) if low else (7,31,127,8191)
    banned=set(tables['omit']) if low else set()
    ok=lambda p:not low or (p+1)%11!=0 or p in (43,373)
    assert {p for p in discount if not ok(p) or (low and p==31)}==banned
    def w(p):return outside[p][2] if p in discount-banned else F(1)
    keys=sorted([q for q in selected if ok(q)],key=lambda p:(min(credit[p],w(p)),credit[p]))
    if low:assert set(keys)==set(tables['lowkeys'])
    delta=1+F(1,2**30)
    eo=F(2,3)*delta*(1+F(1,11**(2 if low else 6)))*(1+F(1,17**8))**4
    const=A**(16+6*low)*(1-F(11,2**23))*prod(w(p) for p in discount)/eo
    if low:const*=F(31*61,32*62)
    configs=[]
    for bits in product((1,0),repeat=len(free)):
        G=tuple(q for q,b in zip(free,bits) if b)
        inside=prod(binprice(p) for p in G+(131071,524287))*(1-F(1,805306368))/delta
        configs.append((G,inside,const/prod(w(p) for p in G)))
    # At every split, relax all remaining debit and membership constraints.
    bounds=[]
    for i,q in enumerate(keys):
        tail=keys[i:]
        bounds.append((q,debit[q],*pair(credit[q]),*pair(w(q)),*pair(prod(credit[t] for t in tail)),
           *pair(prod(min(F(1),credit[t]/w(t)) for t in tail))))
    matches=set()
    nodes=0
    def branch(i,v,x,y,a,b,mask):
        global nodes
        nodes+=1
        if a>b:return
        if i==len(keys):
            if x<=y and (not low or v[0]==0):
                matches.add((vec,G,tuple(sorted(p for j,p in enumerate(keys) if mask>>j&1))))
            return
        q,c,u,z,d,e,f,g,r,s=bounds[i]
        if x*f>y*g or x*a*r>y*b*s:return
        if all(t<=w for t,w in zip(c,v)):
            branch(i+1,tuple(w-t for t,w in zip(c,v)),x*u,y*z,a*e,b*d,mask|(1<<i))
        branch(i+1,v,x,y,a,b,mask)
    total=eligible=0
    for vec in vectors(12,5):
        total+=1
        M=prod(p**e for p,e in zip(S,vec))
        m=M.bit_length()
        ratio=F(2**(m+1),3*M)
        if ratio>=1:continue
        eligible+=1
        den=ratio*charge(vec)
        dep=ratio/A**m
        for G,f,t in configs:
            branch(0,vec,*pair(f/den),*pair(t*dep),0)
    records={(tuple(v),tuple(g),tuple(sorted(e))) for v,g,e in reference}
    assert total==1820 and eligible==1065 and len(reference)==len(records)
    assert matches==records,(matches-records,records-matches)
    print("low" if low else "high",total,eligible,nodes,len(matches),"exact matches",flush=True)
