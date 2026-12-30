"""Recompute all fifteen pieces on the two-table search.
Run with python3 -B check.py /path/to/ember-next or from among
the pinned sibling releases with python3 -B check.py.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
expected='7e52285aeea9629b4ef7a0224908f6a7bb2be452d2ac062e110f5ad8943f5a02'
for folder in ('alisma53','2026-12-28-alisma53'):
    source=root/folder/'check.py'
    if source.is_file():
        data=source.read_bytes()
        assert sha256(data).hexdigest()==expected
        break
else:
    raise FileNotFoundError('Alisma53 check.py')
s=data.decode().split("\nvisit(0,budget-K,",1)[0]
def replace(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
# Alisma already compares the full direct enumeration with the packed
# search. Keep its arithmetic guards and compare every permitted path.
replace('cross_check = True','cross_check = False')
replace('        search(free,r,h,j,K,a,x)','        initial.append((free,r,h,j,K,a,x))')
replace('    g=h-k',"""    stats['nodes']+=1
    g=h-k""")
replace("            stats['in interval']+=1","""            if not permit(5-len(path),p): continue
            edge=(origin,path+(p,))
            assert edge not in edges
            edges.add(edge)
            stats['in interval']+=1""")
replace('            if gcd(p,sieve_product)!=1:',"""            stats['sieve gcd']+=1
            if gcd(p,sieve_product)!=1:""")
replace('            if pow(2,p-1,p)!=1:',"""            stats['Fermat powers']+=1
            if pow(2,p-1,p)!=1:""")
initial=[]
sys.argv=[str(source),str(root)]
ns={'__file__':str(source),'initial':initial}
exec(compile(s,str(source),'exec'),ns)
exec('visit(0,budget-K,ratio(mandatory)/target,set(mandatory),())',ns)
assert [ns['stats'][k] for k in ('visits','leaves','sizes')]==[16577,575,1375]
assert len(initial)==len({(x,h) for _,_,h,_,_,_,x in initial})==1375
print("Catalogue visits 16577, selections 575, size trials 1375")
busy={
 (78295126882229324171621603961650333799562088087141940861319477,22),
 (67997805902350664923676355711700566224744465618096490167962597,22),
 (2378914408226694799693763792056183264049041875160298607714553962469,21)}
special=2166721
fields=('nodes','inspected','direct','outer','sieve gcd','Fermat powers')
print("Columns",*fields,"admitted")
def run(name,gate,permit):
    ns.update(stats=Counter(),permit=permit,edges=set(),depths=Counter())
    for args in initial:
        x,h=args[6],args[2]
        if gate(x,h):
            ns['origin']=(x,h)
            ns['search'](*args)
    v=ns['stats']
    print(name,*(v[f] for f in fields),len(ns['edges']))
    return v,ns['edges']

full,edges=run("All",lambda x,h:True,lambda d,p:True)
assert [full[f] for f in fields]==[5344,79194,100995,21966,25226,4943]
assert ns['depths']=={0:398,1:578,2:2921,3:434,4:34,5:2}
assert len(edges)==43339
assert (full['tier 35'],full['tier 44'])==(4176,50)
# Test the Boolean gates and permits independently of the load estimates.
def heavy(x,h):return (x,h) in busy
counts=Counter()
totals=Counter()
def collect(name,gate,permit):
    v,admitted=run(name,gate,permit)
    counts.update(admitted)
    totals.update(v)
for i in range(4):
    collect('Plain'+str(i),lambda x,h: not heavy(x,h) and x//807%4==i,
            lambda d,p:True)
for i in range(8):
    collect('Major'+str(i),heavy,
            lambda d,p:d!=5 or (p!=special and p//2225%8==i))
for i in range(3):
    collect('Minor'+str(i),heavy,
            lambda d,p:(d!=5 or p==special) and (d!=4 or p//1243%3==i))
assert set(counts)==edges
for (state,path),count in counts.items():
    shared=state in busy and path==(special,)
    assert count==(3 if shared else 1)
assert len([v for v in counts.values() if v>1])==1
assert [totals[f] for f in fields]==[5376,79194,153575,21966,25228,4945]
print("All 43339 admitted paths covered. One first step is shared by all three Minor pieces.")
print("Exploratory arithmetic closed all fifteen pieces.")

