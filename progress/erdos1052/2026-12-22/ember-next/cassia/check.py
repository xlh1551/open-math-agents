"""Build and independently check the Cassia rows against the earlier interval scan."""
from pathlib import Path
from collections import Counter
import sys
import re
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"basil"))
import explore

if not __debug__:
    raise SystemExit("Run with assertions enabled")

# Parent label number, height, proposed proper divisor.
more = [(2,67421,3747097),(2,48221,6362371),(2,116381,8873933),(2,67901,15259547),
        (1,64601,4658579),(1,110261,5834291),(1,105953,81299807)]
extra = {h:(0,p) for h,p in explore.mersenne.items()}
extra.update({h:(6,p) for h,p in explore.seed.items()})
extra.update({h:(k,p) for k,h,p in more})
extra[87221]=(6,6347596839449)
chains = {53813:[174763,43691],71741:[1753,877,439,5],109073:[353647013617,176823506809,5]}

def build():
    tag_ids={"height":3,"label0":0,"label1":1,"label2":2,"seven":4,"index":5}
    for h,tag,p in explore.explore():
        if tag:
            yield h,tag_ids[tag],p
        elif h in extra:
            yield h,*extra[h]
        else:
            assert h in chains
            yield h,7,0

def check(rows):
    heights = [h for h in range(32769,131073) if h%60 in (41,53)]
    assert [h for h,k,p in rows] == heights and len(heights)==3276
    assert {h for h,k,p in rows if k==7} == set(chains)
    for z,(h,k,p) in enumerate(rows):
        assert h == 32801+60*(z//2)+12*(z%2)
        e = 4*h-1
        assert 0<=p<2**43 and 0<=k<8
        if k <= 3:
            n = h if k==3 else (1<<(h+k))-(1<<(k+1))+1
            assert 1<p<n and n%p==0
        elif k==4:
            assert e%7==0
        elif k==5:
            assert p%3==2 and e%p==0
        elif k==6:
            assert p%3==2 and ((1<<e)+1)%p==0
        else:
            labels=chains[h]
            assert all(explore.prime(a) and a not in [2,11,17,19,41,53,79] for a in labels)
            assert ((1<<e)+1)%labels[0]==0
            assert all((a+1)%b==0 for a,b in zip(labels,labels[1:]))
            assert labels[-1]%3==2
    print(len(rows),"rows by tag",sorted(Counter(k for h,k,p in rows).items()),flush=True)
    return [sum(((k<<43)+p)<<(46*i) for i,(h,k,p) in enumerate(rows[b:b+546]))
            for b in range(0,len(rows),546)]

if __name__=="__main__":
    blocks=check(list(build()))
    if sys.argv[1:]==["--generate"]:
        for n in blocks:
            print(hex(n))
    else:
        for i,n in enumerate(blocks):
            source=Path(f"CassiaBlock{i}.lean").read_text()
            assert re.search(r"def cassiaPacked\d : ℕ := (0x[0-9a-f]+)",source)[1]==hex(n)
        print("All table blocks matched")
