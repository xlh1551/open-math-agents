"""Measure the low-branch shortcut in an independent numerical traversal of group 8."""
from collections import Counter
from math import gcd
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
S = ore['prev']['S']

def scan(lo,top,c,V):
    """Collect every shift passing the congruences and coprimality condition."""
    results=[]
    count=0
    def visit(f,x,i,k):
        nonlocal count
        assert 0<x<=top<x*(1<<f)
        count+=1
        if lo<x and x%6==2 and x%11 and gcd(x-1,prev['B100'])==1:
            results.append((x-1,i))
        for a in range(k,len(V)):
            q=V[a]
            if x*q>top:
                break
            visit(f-1,x*q,i,a+int(q not in S))
    for i in range(1,c+1):
        if (1<<i)<=top:
            visit(top.bit_length(),1<<i,i,0)
    return count,results

def compare(lo,top,c,F):
    V=sorted([*S,*F])
    W=V[1:] if V[0]==11 else V
    n,a=scan(lo,top,c,V)
    m,b=scan(lo,top,c,W)
    assert a==b and m<=n
    if V[0]!=11:
        assert n==m
    return n,m,a

def main():
    for F in ([],[7],[7,373],[11,13],[13,73,373]):
        for top in (21,22,23,242,58000):
            compare(0,top,4,F)
    low,h,masks=prev['cases'][7]
    assert low and h==(1,3,2,2,4) and all(7 in M for M in masks)
    stats=Counter()
    def traverse(f,L,j,u,v,F):
        assert min(F,default=11)>=11
        stats['states']+=1
        if ore['tier'](u,v,j,L)!='open':
            return
        lo,top,c=next(ore['windows'](L,j,u,v))
        if top<=lo or not c:
            return
        assert f>0
        n,m,pairs=compare(lo,top,c,F)
        stats['scans']+=1
        stats['full']+=n
        stats['reduced']+=m
        stats['max_full']=max(stats['max_full'],n)
        stats['max_reduced']=max(stats['max_reduced'],m)
        for p,i in pairs:
            if pow(2,p-1,p)==1:
                stats['children']+=1
                traverse(f-1,*ore['child'](u,v,j,F,p,i))
    for state in ore['reduced'](8):
        stats['leaves']+=1
        n,m=stats['full'],stats['reduced']
        traverse(6,*state)
        stats['peak_leaf_full']=max(stats['peak_leaf_full'],stats['full']-n)
        stats['peak_leaf_reduced']=max(stats['peak_leaf_reduced'],stats['reduced']-m)
    assert stats['states']==stats['leaves']+stats['children']==10069
    assert (stats['scans'],stats['full'],stats['reduced'])==(2468,1275350,660401)
    for row in ('leaves states scans children','full reduced','max_full max_reduced','peak_leaf_full peak_leaf_reduced'):
        print(row)
        print(*(stats[k] for k in row.split()))

if __name__=='__main__':
    main()
