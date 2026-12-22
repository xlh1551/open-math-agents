"""Independent prefix, offset and low digit checks."""
from pathlib import Path
import sys
import re
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "endive"))
from check import prefix_rows, R

if not __debug__:
    raise SystemExit("Run with assertions enabled")

high, pairs, raw, thin = prefix_rows(16,(1,),range(8,17))
assert (high,pairs,len(raw),len(thin)) == (250,428,179,51)
print("High prefixes, pairs and distinct rows before/after the mod 8 test",
      high,pairs,len(raw),len(thin))
rows = {int(k):list(map(int,values.split(","))) for k,values in re.findall(
    r"^  \| (\d+) => \[([\d,]+)\]",Path("FennelCheck.lean").read_text(),re.M)}
assert rows == {i:sorted(n for _,t,n in thin if t==i) for i in range(8,17)}

def run(g):
    total = nodes = leaves = calls = maxdepth = 0
    for t,values in rows.items():
        u, w = g+2-2*t, g-t-15
        if u < 27:
            continue
        assert 3<=w<=34 and w<=u
        for n in values:
            total += 1
            N = n >> (17-t)
            r = (N+2**t-3)%15
            stack = [(1,8)]
            while stack:
                a,b = stack.pop()
                nodes += 1
                y = (N-pow(a,-1,b))%b
                if not any((y+b*k)%15==r for k in R):
                    continue
                if b < 2**w:
                    stack.extend(((a,b*2),(a+15*b,b*16)))
                    continue
                leaves += 1
                q = n*2**w+a%2**w
                more = [(a,b,1)]
                while more:
                    x,mod,depth = more.pop()
                    maxdepth = max(maxdepth,depth)
                    calls += 1
                    assert depth<=72 and mod<=2**325
                    if (x*x+2**u-x*q)%mod==0:
                        more.extend(((x,mod*2,depth+1),(x+15*mod,mod*16,depth+1)))
    print("Gap, rows, nodes, leaves, tail calls and maximum depth",
          g,total,nodes,leaves,calls,maxdepth)
    return total,nodes,leaves,calls,maxdepth

assert run(49)==(9,1703,308,4108,41)
assert run(57)==(51,12389,2277,35559,66)
