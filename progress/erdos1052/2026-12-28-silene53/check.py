"""Independent high-tail catalogue, prefix and continuation arithmetic.
The default layout has Myrtle53 and Selago53 in sibling release folders.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import prod, gcd, factorial
from pathlib import Path
import re, sys

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
S = (11,17,19,53,79)
L,B,D,B100 = 22000,2**62,2**500,factorial(100)
levels = [(k,(1564160*16//2**k-70)//16) for k in range(15,7,-1)]
assert [v for k,v in levels]==[43,91,186,377,759,1523,3050,6105]

def read(root,tag,suffix,digest):
    pkg = tag.lower()+'53'
    folder = root/('2026-12-28-'+pkg)
    if not folder.is_dir():
        folder = root/pkg
    raw = (folder/(tag+'53'+suffix+'.lean')).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode()

def parents(root):
    rows = read(root,'Myrtle','Data','5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf')
    rows = literal_eval(rows.split('def myxUniverse : List MyxRow := ')[1].split('\ndef ')[0].strip())
    assert len(rows)==153 and [p for p,c,C in rows]==sorted(set(p for p,c,C in rows))
    high = read(root,'Selago','High','5162e7398ab2d1164c2dd8c309fd44cd3daea8ec3c0b9b3e5c3ccd06be8a98a1')
    tail = {}
    for raw,name in re.findall(r'\((\([0-9, ]+\)),(sgoHigh\d+)\)',high):
        h = literal_eval(raw)
        if h[0]>=4:
            m = high.split('def '+name+' : List (List ℕ) := ')[1].split('\n\n')[0]
            tail[h] = list(map(frozenset,literal_eval(m)))
    assert len(tail)==4 and sum(map(len,tail.values()))==32
    return rows,tail

def search(rows,h,masks):
    # Use the actual integer endpoints and outward-rounded suffix table.
    a = prod(p**i for p,i in zip(S,h,strict=True))
    bits = a.bit_length()
    d,slots = 2**bits,bits-16
    assert 16<=bits<=66 and all({7,31}<=A for A in masks)
    seen = set()
    items = []
    for p,c,kids in rows:
        assert (p+1)%(2**(c+1))==2**c and all(q<p and (p+1)%q==0 for q in kids)
        if p<L and all(q in seen for q in kids) and any(p not in A for A in masks):
            seen.add(p)
            items.append((p,c,frozenset(kids)))
    far = Q(2**28,2**28+1)**11
    cells = [[int(B*far*Q(L,L+1)**e) for e in range(51)]]
    for p,c,_ in reversed(items):
        nxt = cells[-1]
        cells.append([min(x,nxt[e-c]*p//(p+1)) if c<=e else x for e,x in enumerate(nxt)])
    cells.reverse()
    stats = Counter()
    weights = {}
    def advance(u,v,j,F,low,fuel):
        assert u>v>0 and j>=0 and low>=L
        stats['states'] += 1
        cuts = []
        for k,H in levels:
            if u>2**H:continue
            if j<=k:return
            shift = min(120,(H-(u-1).bit_length())//(j-k))
            R = 2**shift
            if R<low:continue
            assert u*R**(j-k)<=2**H
            c = j-k-1
            y = u*D*(R-k-1)
            if (low+1-c)*y>(low+1)*R*v*(D+1):return
            if u*D*(R-j)>v*(D+1)*R:
                top = min(R,c*y//(y-v*(D+1)*R))
                cuts.append((max(low,v//(u-v)+1),top,c))
        assert cuts
        if any(lo>=top or c==0 for lo,top,c in cuts):return
        assert fuel>0
        stats['scans'] += 1
        lo,top,c = cuts[0]
        factors = sorted(set(S)|F)
        stack = [(2**i,i,0) for i in range(1,c+1) if 2**i<=top]
        while stack:
            x,i,start = stack.pop()
            stats['products'] += 1
            if x>lo and x%6==2 and gcd(x-1,B100)==1:
                p = x-1
                new = {q for q in F if x%q}|{p}
                g = gcd(u*p,v*x)
                advance(u*p//g,v*x//g,j-i,new,x,fuel-1)
            for t in range(start,len(factors)):
                q = factors[t]
                if x*q>top:break
                stack.append((x*q,i,t+int(q not in S)))
    def visit(i,e,x,y,F,live,path):
        stats['nodes'] += 1
        weight = 1
        if y*a<x*d and x*cells[i][e]*d*D<=y*B*a*(D+1):
            if i==len(items):
                stats['leaves'] += 1
                before = 24*stats['states']+stats['products']
                g = gcd(x*d,y*a)
                advance(x*d//g,y*a//g,e+11,F,L,2)
                weight += 24*stats['states']+stats['products']-before
            else:
                p,c,kids = items[i]
                weight += visit(i+1,e,x,y,F,live,path+'0')
                keep = [A for A in live if p not in A]
                if c<=e and kids<=F and keep:
                    weight += visit(i+1,e-c,x*p,y*(p+1),(F-kids)|{p},keep,path+'1')
        weights[path] = weight
        return weight
    visit(0,slots,1,1,set(),masks,'')
    return (len(items),*(stats[k] for k in ('nodes','leaves','states','scans','products'))),weights

def audit_paths(weights):
    # Decode the reverse-order path literals and each exact projection used in the proof.
    refs = {}
    spent = []
    for file in sorted(here.glob('Silene53Part*.lean')):
        body = file.read_text()
        name, = re.findall(r'^theorem (sli_bin_\d+) :',body,re.M)
        paths = []
        for raw in re.findall(r'sliPart \[([truefals,]+)\] = true',body):
            bits = raw.split(',')
            assert set(bits)<={'true','false'}
            paths.append(''.join('1' if b=='true' else '0' for b in reversed(bits)))
        assert paths
        spent.append(sum(weights.get(p,1) for p in paths))
        for i,p in enumerate(paths):
            ref = name + '.2'*i + ('.1' if i+1<len(paths) else '')
            assert ref not in refs
            refs[ref] = p
    body = (here/'Silene53Complete.lean').read_text()
    term = body.split('theorem sli_root : sliPart [] = true :=')[1].split('theorem sli_c')[0]
    tokens = iter(term.replace('(',' ( ').replace(')',' ) ').split())
    def descend(path):
        token = next(tokens)
        if token=='(':
            assert next(tokens)=='sli_join'
            descend(path+'0')
            descend(path+'1')
            assert next(tokens)==')'
        else:
            assert refs.pop(token)==path
    count = len(refs)
    descend('')
    assert not refs and next(tokens,None) is None
    print('sliC verified paths',count,'in',len(spent),'parts, estimated work',*spent)

def main():
    root = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
    rows,tail = parents(root)
    raw = (here/'Silene53Data.lean').read_text()
    entries = [(tag,literal_eval(text)) for tag,text in
               re.findall(r'^def (sli\w+) : SliEntry := (.+)$',raw,re.M)]
    names = raw.split('def sliCases : List SliEntry := [')[1].split(']')[0].split(',')
    assert [tag for tag,row in entries]==names and len(set(names))==len(names)==9
    for v,pool in tail.items():
        for F in pool:
            assert any(h==v and any(set(A)<=F for A in masks) for _,(h,masks) in entries)
    print('All 32 masks across four high vectors are covered.')
    print('Case, rows, visits, leaves, states, scans, products')
    totals = Counter()
    for tag,(h,masks) in entries:
        assert h in tail and all(any(set(A)<=F for F in tail[h]) for A in masks)
        stats,weights = search(rows,h,list(map(frozenset,masks)))
        totals.update(dict(enumerate(stats)))
        print(tag,*stats)
        if tag=='sliC':audit_paths(weights)
    print('Total',*(totals[i] for i in range(6)))

if __name__=='__main__':
    main()
