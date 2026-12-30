"""Independent audit of Alnus packed table literals and dispatch."""
from collections import defaultdict
from pathlib import Path
import re
if not __debug__: raise RuntimeError('Enable assertions')
base35=[151,241,373,577,631,967,1153,1291,1801,1933,2887,3001,3343,4027,4597,4663,4831,5167,5323,5737,7207,8053,9157]
units=[r for r in range(1536) if r%6 in (1,5)]
for bits,base,sizes,visits in [(35,base35,[4222,4356,4437,4399],[74839,79223,81823,80938]),(44,base35[:6],[3435,3431,3445,3417],[49158,49058,49421,48540])]:
    primes=sorted([11,17,19,53,79]+base)
    rows=defaultdict(list)
    def walk(n,start):
        rows[n%1536].append(n)
        for i in range(start,len(primes)):
            p=primes[i]
            if n*p>2**bits: break
            walk(n*p,i if p in (11,17,19,53,79) else i+1)
    walk(1,0)
    for r in rows: rows[r].sort()
    assert sorted(rows)==units
    assert [sum(len(rows[r]) for r in units if r//384==q) for q in range(4)]==sizes
    assert [sum(len(rows[r])*(len(rows[r])+1)//2 for r in units if r//384==q) for q in range(4)]==visits
    text=(Path(__file__).resolve().parent/f'Alnus53Data{bits}.lean').read_text()
    assert f'def aln{bits}Base : List ℕ := ['+', '.join(map(str,base))+']' in text
    # Rebuild the entire canonical dispatch from independently enumerated rows.
    defs=[]
    def tree(rs, threshold):
        if len(rs)==threshold:
            if threshold==1:
                return str(sum(x << (45*i) for i,x in enumerate(rows[rs[0]])))
            name=f'aln{bits}Block{threshold}R{rs[0]}'
            body=tree(rs,16 if threshold==128 else 1)
            defs.append(f'def {name} (r : ℕ) : ℕ :=\n  {body}\n\n')
            return f'({name} r)'
        h=len(rs)//2
        return f'(bif Nat.blt r {rs[h]} then {tree(rs[:h],threshold)} else {tree(rs[h:],threshold)})'
    root=tree(units,128)
    expected=''.join(defs)+f'def aln{bits}Table (r : ℕ) : ℕ :=\n  bif (Nat.blt r 1536 && (r % 6 == 1 || r % 6 == 5)) then\n    '+root+'\n  else 0\n\n'
    assert expected in text
    print('bits',bits,'quarter entries',sizes,'digit visits',visits,'dispatch verified')
