"""Independent checks for Vinca53.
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
parent='Viola53Complete'
text={}
claims=[]
for suffix in ('Series', 'Leaves', 'Complete'):
    module='Vinca53'+suffix
    src=(here/(module+'.lean')).read_text()
    assert re.findall(r'^import (\w+)',src,re.M)==[parent]
    names=re.findall(r'^theorem (\w+)',src,re.M)
    assert names and names==re.findall(r'^#print axioms (\w+)',src,re.M)
    text[suffix]=src
    claims+=names
    parent=module
assert len(set(claims))==len(claims)==8
print('Vinca53',len(text),'modules,',len(claims),'theorems')
assert "arn_deficit_bound D sub" in text["Complete"] and "vncRoom W A" in text["Leaves"]
assert "l * (m+1) ≤ P*m ∧ (P-u) * (m-1) ≤ 2 * (A.card+2 : ℚ) * P" in text["Complete"]
# Independent finite examples verifying the combinatorial inequalities.
# Each odd divisor here has multiplicity at most one over all shifts.
vertices = [7,13,31,37,43,61,67,73,127,157,271,487,541,4621,8191]
def prime(q):
    return q>1 and all(q%d for d in range(2,isqrt(q)+1))
def factors(r):
    x = r+1
    while x%2==0:x//=2
    fs = frozenset(q for q in range(3,x+1,2) if x%q==0 and prime(q))
    assert prod(fs)==x
    return fs
assert all(prime(r) and r%6==1 for r in vertices)
odd = {r:factors(r) for r in vertices}
samples = count = 0
for i in range(1,len(vertices)+1):
    for seq in combinations(vertices,i):
        W = frozenset(seq)
        allp = frozenset().union(*(odd[r] for r in W))
        if len(allp)!=sum(len(odd[r]) for r in W):continue
        A = allp-W
        leaves = {r for r in W if not odd[r]&W}
        paid = {r for r in leaves if odd[r]}
        free = leaves-paid
        m = min(W)
        assert len(paid)<=len(A)
        wt = lambda xs:sum((Q(1,q-1) for q in xs),Q(0))
        assert wt(free)<=Q(2,m-1)
        assert wt(paid)<=Q(len(A),m-1)
        R = prod(Q(q,q+1) for q in W)
        assert 1-R<=wt(W)<=2*wt(leaves)<=Q(2*(len(A)+2),m-1)
        P = Q(11,13)
        l = u = P*R
        assert l*(m+1)<=P*m and (P-u)*(m-1)<=2*(len(A)+2)*P
        samples+=1
        count+=bool(paid and free and W-leaves)
assert count>0
print("Verified",samples,"nonempty finite examples with distinct odd factors")
print("Mixed examples with internal vertices and both kinds of terminal",count)
