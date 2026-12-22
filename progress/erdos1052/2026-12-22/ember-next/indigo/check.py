"""Independent inversion and residue filters above powers of two."""
from itertools import product
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("Run with assertions enabled")
import runpy
residue = runpy.run_path(str(Path(__file__).resolve().parent.parent / "hyssop" / "check.py"))["residue"]
from explore import leaves, rows, legal

cases = [(9,14,23),(10,24,25),(15,26,35),(16,36,36),(20,37,None)]

def hits(w,W,last):
    for z in rows(w,W,1):
        for c,a,u in product(range(1,16,2),range(4,8),range(9,17,2)):
            e=2**a+c
            t=z//c
            if e%6!=1 or e%5==0 or z%c or t%4!=2:
                continue
            if last and t>2**((last-12)//2):
                continue
            r=u-a+8
            if (t+residue(e,u)-2**r)%120:
                continue
            for b in range(1,t.bit_length()+2):
                if 2**b<=t-1 or (b>=2 and 2**(b-2)>=t+1) or (2*(a+b)-u-e)%8:
                    continue
                yield (z,c,a%4,u%8,t,b)
if __name__=='__main__':
    expected = {(18,5),(54,7),(274,9),(11962,15)}
    pairs = set()
    total = 0
    for (w,W,last),count,kept in zip(cases,[10,14,69,95,345],[6,4,13,9,15]):
        words = list(leaves(w))
        total += len(words)
        assert len(words)==count
        by_word = rows(w,W,1)
        by_z = [z for z in range(6,2**w,8) if legal(W,pow(3+z,-1,2**W)-1)]
        assert by_z==by_word and len(by_z)==kept
        filtered = list(hits(w,W,last))
        for z,c,A,U,t,b in filtered:
            # Endpoints of the coarser interval for q/2^a.
            # For t=18 the signed equation sharpens the upper endpoint.
            assert t-1>2**(b-2)*5//4
            if t==18:
                assert c==15 and (2**(A+4)+c)%8==7
                assert 4*t<=9*2**(b-2)
            else:
                assert 4*(t+1)<=9*2**(b-2)
            pairs.add((t,b))
        print(w,W,count,kept,sorted({(t,b) for *_,t,b in filtered}))
    assert total==533 and pairs==expected
    shifts = {(c,54+(a+1)%2-2*(c-1).bit_length())
              for a,c in product(range(57,65),range(1,16))
              if (2**a+c)%6==1 and (2**a+c)%5}
    assert sorted(shifts)==[(3,51),(5,48),(9,47),(11,46),(15,47)]
    print("Offsets and shifts above",sorted(shifts))
