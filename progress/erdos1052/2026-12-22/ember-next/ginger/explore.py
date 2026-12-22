"""Exploratory tests for the next two near-power exclusions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "endive"))
from check import legal

def leaves(w):
    todo = [(1,8)]
    while todo:
        a,b = todo.pop()
        if b>=2**w:
            yield a
        else:
            todo.extend(((a,2*b),(a+15*b,16*b)))

def rows(w,W,sign):
    result = []
    for a in leaves(w):
        z = (sign*(pow(a,-1,2**w)-3))%2**w
        x = pow(3+sign*z,-1,2**W)
        if legal(W,x-1):
            result.append(z)
    return sorted(result)

if __name__ == '__main__':
    for w,W in [(9,15),(10,25),(15,26),(20,37)]:
        keep = rows(w,W,-1)
        print("Below",w,W,len(list(leaves(w))),keep)
        assert keep==[2]
    for w,W,last in [(9,14,23),(10,24,25),(15,26,35),(20,36,45)]:
        keep = rows(w,W,1)
        cases = []
        for r in range(W,last+1):
            for c in range(1,16,2):
                if (2**(1+r%2)+c)%6!=1:
                    continue
                for z in keep:
                    if z%c or z//c%4!=2 or z//c>2**((r-12)//2):
                        continue
                    cases.append((r,c,z))
                    x = pow(3+z-c*2**r,-1,2**(r+6))
                    assert not legal(r+6,x-1)
        print("Above",w,W,len(list(leaves(w))),len(keep),len(cases))
