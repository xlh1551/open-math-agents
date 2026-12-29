"""Independent checks for Watercress53.
Usage: python3 -B check.py [ROOT]. The default ROOT is the package parent.
The transfers to the actual binary forest are the content of the Lean files.
"""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from math import prod, isqrt
from pathlib import Path
from itertools import combinations
import re,sys
if not __debug__:raise RuntimeError('Enable assertions')
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
def read(package,file,digest):
    for d in [root/package,*sorted(root.glob('20??-??-??-'+package),reverse=True)]:
        if not (d/file).is_file():continue
        data=(d/file).read_bytes()
        assert sha256(data).hexdigest()==digest
        return data.decode()
    raise FileNotFoundError(file)
parent='Wallflower53Complete'
text={}
claims=[]
for suffix in ('Lower', 'Upper', 'Range', 'Search', 'Complete'):
    module='Watercress53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==9
print('Watercress53',len(text),'modules,',len(claims),'theorems')
table=read('viscaria53','Viscaria53Table.lean','3263f1aa6890db469e38c983b59109ec07b6707c3f2c47ad21c613f428b4caf7')
rows = literal_eval(table.split("def vsaRows : List VsaRow := ")[1].split("\n\n")[0])
assert 'def wcrScale : ℕ := 2^55' in text['Lower']
assert '(s*b-1) / (a*(s+1)-s*b) + 1' in text['Lower']
assert '2*(k+2)*a*s / (a*s-(s+1)*b) + 1' in text['Upper']
assert 'wcrRun f (q+1) (a*q) (b*(q+1)) (q::B)' in text['Search']
assert '0, _, _, _, _ => false' in text['Search']
assert 'wcrRun 28 0 r.2.1 r.2.2 r.1' in text['Complete']
def ceil(q):return -(-q//1)
def limits(s,a,b,k):
    assert b>0 and a*s>(s+1)*b
    r,c=Q(a,b),Q(s+1,s)
    lo,hi=ceil(1/(c*r-1)),1+2*(k+2)*r//(r-c)
    assert lo==(s*b-1)//(a*(s+1)-s*b)+1
    assert hi==2*(k+2)*a*s//(a*s-(s+1)*b)+1
    assert (lo-1)*r<lo/c and lo*r>=(lo+1)/c
    assert (hi-1)*(r-c)<=2*(k+2)*r<hi*(r-c)
    return lo,hi
checks=0
for s in (1,5,64,2**55):
    for b in range(1,26):
        for a in range((s+1)*b//s+1,(s+1)*b//s+21):
            for k in range(10):
                limits(s,a,b,k)
                checks+=1
assert checks==20000
print(checks,"exact endpoint comparisons")
keys={7,31,37,43,67,127,157,211,271,607,1087,2311,3391,8191}
def visit(pool,a,b,prev,depth):
    lo,hi=limits(2**55,a,b,len(pool))
    lo=max(lo,prev)
    yes=[]
    cases=0
    for d in range(len(pool)+1):
        for spent in combinations(pool,d):
            for shift in range(1,(hi+1).bit_length()+1):
                q=2**shift*prod(spent)-1
                if q<lo or q>hi or q%6!=1 or q in keys:continue
                cases+=1
                pr=all(q%p for p in range(2,isqrt(q)+1))
                assert pr==(pow(5,q-1,q)==1)
                if pr:yes.append((q,spent))
    print("depth",depth,"range",lo,hi,"candidates",cases,"continue",sorted(q for q,_ in yes))
    if depth==0:return False
    for q,spent in sorted(yes):
        rest=(set(pool)-set(spent))|{q}
        assert Q(a*q,b*(q+1))==Q(a,b)*Q(q,q+1)
        if not visit(sorted(rest),a*q,b*(q+1),q+1,depth-1):return False
    return True
row=rows[10]
assert row==([17,43,2311,13567],68757868041,68719476736)
print('Eleventh row')
assert visit(*row,0,28)
print('Insufficient depth')
assert not visit(*row,0,4)
