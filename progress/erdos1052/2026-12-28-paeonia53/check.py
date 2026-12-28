"""Replay the proof with product-set expansion, direct small divisors and exact fractions."""
from ast import literal_eval
from collections import Counter
from math import gcd, factorial
from pathlib import Path
from hashlib import sha256
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
source = here.parent / "2026-12-28-orris53"
if not source.is_dir():
    source = here.parent / "orris53"
src = source / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "c14715ac1be404faa6c4ebaa6f339a0ef13a902c015ce208b4f903054991f131"
prev = run_path(str(src))

tier,windows,child,reduced = (prev[k] for k in ('tier','windows','child','reduced'))
cases = prev['prev']['cases']
other = here.parent / "2026-12-28-oxalis53"
if not other.is_dir():
    other = here.parent / "oxalis53"
spec = other / 'check.py'
assert sha256(spec.read_bytes()).hexdigest()=='29e54e2703f18668b7809152cf12ee6697d13999c037e64fc83ef3ac25832459'
products = run_path(str(spec))['products']
B100 = factorial(100)

def replay(group,depth):
    low,h,_ = cases[group-1]
    stats = Counter()

    def descend(d,L,j,u,v,F):
        stats['states']+=1
        rule = tier(u,v,j,L)
        if rule!='open':
            stats[rule]+=1
            return
        # Only use the first valid level. One successful level suffices.
        lo,top,c = next(windows(L,j,u,v))
        if top<=lo or not c:
            stats['empty']+=1
            return
        assert d<depth and L>373
        stats['scans']+=1
        stats['depth']=max(d+1,stats['depth'])
        stats['largest']=max(top,stats['largest'])
        count,pairs = products(lo,top,c,F)
        stats['products']+=count
        for x,i in pairs:
            if x%6!=2 or (low and x%11==0):
                continue
            p = x-1
            ok = all(p%q for q in range(2,101))
            assert ok==(gcd(p,B100)==1)
            if ok:
                assert i==(x & -x).bit_length()-1 and lo<=p<top
                stats['next']+=1
                descend(d+1,*child(u,v,j,F,p,i))

    for state in reduced(group):
        stats['leaves']+=1
        descend(0,*state)
    assert stats['states']==stats['next']+stats['leaves']==stats['den']+stats['two']+stats['empty']+stats['scans']
    assert stats['depth']==depth
    print(group,*(stats[k] for k in ('leaves','den','two','empty','scans','products','next','depth','largest')))
    return stats

def main():
    src = (here/'Paeonia53Complete.lean').read_text()
    keep = src.split('if b then ')[1].split('/--')[0].strip().split('else')
    for text,indices in zip(keep,((8,9),(13,17,19)),strict=True):
        assert literal_eval(text.strip())==[cases[t-1][1] for t in indices]
    print('group leaves denominator price empty scans products children depth largest_shift_bound')
    for group,depth,expected in ((5,1,25),(12,2,139)):
        assert replay(group,depth)['next']==expected

if __name__=='__main__':
    main()
