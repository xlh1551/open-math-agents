"""Independent checks for Wallflower53.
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
parent='Viscaria53Complete'
text={}
claims=[]
for suffix in ('Filter', 'Subsets', 'Double', 'Complete'):
    module='Wallflower53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==8
print('Wallflower53',len(text),'modules,',len(claims),'theorems')
table = read("viscaria53","Viscaria53Table.lean","3263f1aa6890db469e38c983b59109ec07b6707c3f2c47ad21c613f428b4caf7")
rows = literal_eval(table.split("def vsaRows : List VsaRow := ")[1].split("\n\n")[0])
keys = {7,31,37,43,67,127,157,211,271,607,1087,2311,3391,8191}
assert "wlfPow p (Nat.log2 p/6+1) (p-1) % p == 1" in text["Filter"]
assert "p%6 == 1 && decide (p ∉ tlxU) && wlfFermat p" in text["Filter"]
assert "wlfDouble lo hi visit 48" in text["Complete"]
assert "vltReady n S (W.erase m) (m::B).toFinset" in text["Complete"]
def prime(p):return p>1 and all(p%i for i in range(2,isqrt(p)+1))
def power(p):
    acc = 1
    for i in reversed(range((p.bit_length()-1)//6+1)):
        acc = acc**64 * 5**((p-1) >> (6*i) & 63) % p
    return acc
for p in range(2,4097):
    assert power(p)==pow(5,p-1,p)
    if prime(p) and p!=5:assert power(p)==1
assert not prime(781) and power(781)==1
print("4095 base-five power checks and pseudoprime 781")
def all_subsets(pool):
    for n in range(len(pool)+1):
        for D in combinations(pool,n):yield D
def run(pool,lo,hi):
    # Enumerate each exponent and subset explicitly, without early pruning.
    need = {}
    for D in all_subsets(pool):
        for k in range(1,(hi+1).bit_length()+1):
            p = 2**k*prod(D)-1
            if lo<=p<=hi and p%6==1 and p not in keys:
                assert p not in need and power(p)==pow(5,p-1,p)
                if prime(p):assert power(p)==1
                need[p] = set(pool)-set(D)
    # Compare against the bounded split-and-double procedure.
    got = {}
    def select(rest,x,kept):
        if rest:
            q,*tail=rest
            select(tail,x,[q]+kept)
            if x*q<=hi+1:select(tail,x*q,kept)
            return
        for k in range(48):
            if x>hi+1:break
            p=x-1
            if x>lo and p%6==1 and p not in keys:
                assert p not in got
                got[p]=set(kept)
            x*=2
        assert x>hi+1
    select(pool,2,[])
    assert need==got
    return len(need),sorted(p for p in got if power(p)==1)
assert len(rows)==17
count=passed=0
c=Q(2**55+1,2**55)
for j,(pool,a,b) in enumerate(rows,1):
    r=Q(a,b)
    assert r>c and all(prime(p) for p in pool)
    lo = max(4, -(-Q(1)//(c*r-1)))
    hi = 1+2*(len(pool)+2)*r//(r-c)
    n,yes=run(pool,lo,hi)
    if j==11:
        assert yes==[4621,5503]
        assert run(pool,1701,313968)[1]==[4621,5503,73951,131071]
        assert "1701 313968 [17,43,2311,13567]" in text["Complete"]
    count+=n
    passed+=len(yes)
    print("root",j,"interval",lo,hi,"candidates",n,"retained",len(yes))
print("17 initial pools,",count,"candidates and",passed,"retained by base five")
