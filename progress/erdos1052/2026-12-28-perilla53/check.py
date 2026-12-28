"""Compare high continuation scans with subset expansion and check the ordered key hits."""
from ast import literal_eval
from collections import Counter
from math import gcd, prod
from fractions import Fraction as Q
from re import findall
from pathlib import Path
from hashlib import sha256
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
source = here.parent / "2026-12-28-paeonia53"
if not source.is_dir():
    source = here.parent / "paeonia53"
src = source / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "ba06ce45eb2651477b1ecd0966604447154084e3d2402e4265b17369fa890b94"
prev = run_path(str(src))

ore = prev['prev']
ole = ore['prev']
S,L,B,R,D,rows = (ole[k] for k in ('S','L','B','R','D','rows'))
source = (here/'Perilla53Complete.lean').read_text()
keys = {}
for number,data in findall(r'def psf13_k(\d+) : PnxKey :=\s*(\([^\n]+\))',source):
    f,l,j,u,v,J = literal_eval(data)
    assert J==sorted(set(J),reverse=True)
    keys[int(number)]=(f,l,j,u,v,tuple(J))
assert sorted(keys)==[39,40,41]
bits, = findall(r'pnxPiece false \(ppvVector false\) \(ppvMasks false\) \[([a-z,]+)\]',source)
path = list(reversed(bits.split(',')))
assert len(path)==37 and set(path)=={'true','false'}

def prefix():
    low,h,masks = prev['cases'][12]
    assert not low and h==(0,4,3,3,2)
    pr=prod(p**e for p,e in zip(S,h,strict=True))
    m=pr.bit_length()
    a,d=pr,1<<m
    budget=m-16
    allowed=set()
    entries=[]
    for p,c,C in rows:
        if p>=L:
            continue
        if any(p not in A for A in masks) and allowed.issuperset(C):
            entries.append((p,c,C))
            allowed.add(p)
    assert len(entries)>=len(path)
    suffix=[[int(B*Q(R,R+1)**11*Q(L,L+1)**e) for e in range(budget+1)]]
    for p,c,_ in reversed(entries):
        t=suffix[-1]
        suffix.append([min(n,t[e-c]*p//(p+1)) if c<=e else n for e,n in enumerate(t)])
    suffix.reverse()
    def visit(i,x,y,e,J,M):
        u,v=x*d,y*a
        if u<=v or u*suffix[i][e]*D>v*B*(D+1):
            return
        if i==len(entries):
            g=gcd(u,v)
            yield (6,L,e+11,u//g,v//g,J)
            return
        p,c,C=entries[i]
        if i>=len(path) or path[i]=='false':
            yield from visit(i+1,x,y,e,J,M)
        if (i>=len(path) or path[i]=='true') and c<=e and set(C)<=set(J):
            live=[A for A in M if p not in A]
            if live:
                yield from visit(i+1,x*p,y*(p+1),e-c,(p,)+tuple(q for q in J if q not in C),live)
    return list(visit(0,1,1,budget,(),masks))


def compare(lo,top,c,F):
    full,pairs=prev['products'](lo,top,c,F)
    expected=[(x,i) for x,i in pairs if x%6==2]
    V=sorted(F.union(S))
    safe=all(q>=2 and (q<=53 or q%3==1) for q in V)
    visits=0
    seen=[]
    def visit(f,x,i,k):
        nonlocal visits
        visits+=1
        assert 0<x<=top<x*(1<<f)
        if x>lo and x%6==2:
            seen.append((x,i))
        for a in range(k,len(V)):
            q=V[a]
            if x*q>top or (safe and q>53 and x%3!=2):
                break
            visit(f-1,x*q,i,a+int(q not in S))
    for i in range(1,c+1):
        if 1<<i<=top:
            visit(top.bit_length(),1<<i,i,0)
    assert sorted(seen)==expected and visits<=full
    if not safe:
        assert full==visits
    return full,visits,expected

def walk(roots,refs):
    known={keys[n]:n for n in refs}
    hits=Counter()
    stats=Counter()
    def descend(state):
        if state in known:
            hits[known[state]]+=1
            return
        f,L,j,u,v,J=state
        stats['states']+=1
        if ore['tier'](u,v,j,L)!='open':
            return
        lo,top,c=next(ore['windows'](L,j,u,v))
        if top<=lo or not c:
            return
        assert f>0 and all(q<=53 or q%3==1 for q in J)
        full,fast,pairs=compare(lo,top,c,frozenset(J))
        stats['full']+=full
        stats['fast']+=fast
        stats['scans']+=1
        for x,i in pairs:
            p=x-1
            if gcd(p,prev['B100'])!=1 or pow(2,p-1,p)!=1:
                continue
            m,b,a,d,T=ore['child'](u,v,j,frozenset(J),p,i)
            after=(p,)+tuple(q for q in J if x%q)
            assert frozenset(after)==T
            descend((f-1,m,b,a,d,after))
    for state in roots:
        descend(state)
    assert hits==Counter(refs)
    return stats

def main():
    for F in ([],[7],[7,13,43],[59],[61,67,71],[73,373]):
        for top in (106,118,122,22000,58000):
            compare(0,top,5,frozenset(F))
    leaves=prefix()
    assert leaves
    print("task roots states scans full_products residue_products")
    total=Counter()
    for n,refs in [(39,[]),(40,[39]),(41,[]),(139,[40,41])]:
        states=[keys[n]] if n in keys else leaves
        result=walk(states,refs)
        total+=result
        print(n,len(states),*(result[k] for k in ('states','scans','full','fast')))
    assert total==walk(leaves,[])
    print("all",len(leaves),*(total[k] for k in ('states','scans','full','fast')))

if __name__=='__main__':
    main()
