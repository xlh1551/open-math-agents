"""Recompute the two reuse sites and check the exact ordered residual states."""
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
source = (here/'Passiflora53Complete.lean').read_text()
keys = {}
for number,data in findall(r'def psf08_k(\d+) : PnxKey :=\s*(\([^\n]+\))',source):
    f,l,j,u,v,J = literal_eval(data)
    assert J==sorted(set(J),reverse=True)
    keys[int(number)]=(f,l,j,u,v,tuple(J))
assert sorted(keys)==[30,66,94]
bits, = findall(r'pnxPiece true \(ppvVector true\) \(ppvMasks true\) \[([a-z,]+)\]',source)
path = list(reversed(bits.split(',')))
assert len(path)==40 and set(path)=={'true','false'}

def prefix():
    low,h,masks = prev['cases'][7]
    assert low and h==(1,3,2,2,4)
    pr=prod(p**e for p,e in zip(S,h,strict=True))
    m=pr.bit_length()
    a,d=128*pr,121<<m
    budget=m-22
    allowed=set()
    entries=[]
    for p,c,C in rows:
        if p>=L or ((p+1)%11==0 and p not in (43,373)):
            continue
        if any(p not in A for A in masks) and allowed.issuperset(C):
            entries.append((p,c,C))
            allowed.add(p)
    assert len(entries)==45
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

def run(roots,known=None):
    stats=Counter()
    def descend(state):
        if state==known:
            stats['hit']+=1
            return
        f,L,j,u,v,J=state
        stats['states']+=1
        if ore['tier'](u,v,j,L)!='open':
            return
        lo,top,c=next(ore['windows'](L,j,u,v))
        if top<=lo or not c:
            return
        assert f>0
        total,pairs=prev['products'](lo,top,c,frozenset(J))
        stats['products']+=total
        for x,i in pairs:
            if x%6!=2 or x%11==0: continue
            p=x-1
            if gcd(p,prev['B100'])!=1 or pow(2,p-1,p)!=1: continue
            m,b,a,d,T=ore['child'](u,v,j,frozenset(J),p,i)
            after=(p,)+tuple(q for q in J if x%q)
            assert frozenset(after)==T
            descend((f-1,m,b,a,d,after))
    for root in roots:
        descend(root)
    return stats

def main():
    roots=prefix()
    assert roots
    print('task roots states products reused_key states_saved products_saved')
    for task,states,number in ((66,[keys[66]],30),(95,roots,94)):
        child=run([keys[number]])
        full=run(states)
        short=run(states,keys[number])
        assert short.pop('hit')==1 and short+child==full
        print(task,len(states),full['states'],full['products'],number,child['states'],child['products'])

if __name__=='__main__':
    main()
