"""Check the surviving rows and replay every split with a separate product expansion."""
from ast import literal_eval
from collections import Counter
from math import gcd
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

cases = prev['cases']
ore = prev['prev']

def split(group):
    """Treat paths as a binary prefix code and check exact coverage."""
    text = (here/f'Papaver53G{group:02}.lean').read_text()
    low,h,_ = cases[group-1]
    b,name = ('true','Low') if low else ('false','High')
    cut=text.split(f'theorem ppv_g{group:02} :')[0]
    paths = findall(r'pnxPiece (true|false) (\([0-9,]+\)) \(mmx(Low|High)Groups\[(\d+)\]!\).2 \[([true,fals]+)\] = true',cut)
    assert paths and cut.count('pnxPiece')==len(paths)
    trie={}
    for branch,vector,table,idx,bits in paths:
        assert (branch,literal_eval(vector),table,int(idx))==(b,h,name,(group-1)%11)
        node=trie
        for bit in reversed(bits.split(',')):
            assert bit in ('true','false') and 'leaf' not in node
            node=node.setdefault(bit,{})
        assert not node
        node['leaf']=True
    def check(node):
        if 'leaf' in node:
            return 1
        assert set(node)=={'true','false'}
        return check(node['true'])+check(node['false'])
    assert check(trie)==len(paths)
    return len(paths)

def replay(group):
    low,h,_=cases[group-1]
    stats=Counter()
    def go(f,L,j,u,v,F):
        stats['states']+=1
        short=ore['tier'](u,v,j,L)
        if short!='open':
            stats[short]+=1
            return
        lo,top,c=next(ore['windows'](L,j,u,v))
        if top<=lo or not c:
            stats['empty']+=1
            return
        assert f and lo>373
        stats['scans']+=1
        size,shifts=prev['products'](lo,top,c,F)
        stats['products']+=size
        for x,i in shifts:
            if x%6!=2 or (low and x%11==0):
                continue
            p=x-1
            if gcd(p,prev['B100'])!=1 or pow(2,p-1,p)!=1:
                continue
            stats['child']+=1
            go(f-1,*ore['child'](u,v,j,F,p,i))
    for state in ore['reduced'](group):
        stats['leaves']+=1
        go(6,*state)
    assert stats['states']==stats['leaves']+stats['child']==sum(stats[t] for t in ('den','two','empty','scans'))
    print(group,split(group),*(stats[k] for k in ('leaves','den','two','empty','scans','products','child')))
    return stats

def main():
    src=(here/'Papaver53Complete.lean').read_text()
    keep=src.split('if b then ')[1].split('def ppvMasks')[0].strip().split('else')
    for text,t in zip(keep,(8,13),strict=True):
        low,h,masks=cases[t-1]
        assert low==(t==8) and literal_eval(text.strip())==h
        assert [x for b,v,x in cases if b==low and v==h]==[masks]
        name='Low' if low else 'High'
        assert f'(mmx{name}Groups[{(t-1)%11}]!).2' in src
        print('Remaining group',t,'vector',h,'masks',len(masks))
    print('group paths leaves denominator price empty scans products children')
    for group,expected in ((19,320),(9,722),(17,1266)):
        assert replay(group)['child']==expected

if __name__=='__main__':
    main()
