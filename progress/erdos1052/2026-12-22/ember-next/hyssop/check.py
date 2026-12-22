"""Independent checks for the lower side of a power of two."""
from pathlib import Path
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "ginger"))
from explore import leaves, legal

def residue(e,u):
    # Reconstruct ek modulo 8 and 15, then divide by e modulo 120.
    sign = 1 if e%8 in (1,7) else -1
    k15 = (2-2**(e%4)+(2**(e%8//2)-sign)*2**((u%8+3)//2))%15
    ek = next(i for i in range(2,120,8) if i%15==k15)
    return ek*pow(e,-1,120)%120

if __name__ == '__main__':
    total = 0
    for w,W,expected in [(9,15,10),(10,25,14),(15,26,69),(20,37,345)]:
        words = list(leaves(w))
        assert len(words)==expected
        # Enumerate all potential Z congruent to 2 modulo 4 independently.
        passed = [z for z in range(2,2**w,4)
                  if (3-z)%8==1 and legal(W,pow(3-z,-1,2**W)-1)]
        via_words = [(3-pow(t,-1,2**w))%2**w for t in words]
        assert passed==[2]
        assert [z for z in via_words if legal(W,pow(3-z,-1,2**W)-1)]==passed
        print("w, W, leaves, surviving values",w,W,expected,passed)
        total += expected
    assert total==438
    codes = []
    for a,u in product(range(4,8),range(9,17,2)):
        e = 2**a-1
        if e%6!=1:
            continue
        k = residue(e,u)
        r = u-a+8
        if (k+2-2**r)%120==0:
            codes.append((a%4,u%8,e%120,k))
            assert (u+e-2*a)%8==0
    assert codes==[(3,7,7,14)]
    print("a mod 4, u mod 8, e mod 120, k mod 120",codes)
    shifts = set()
    for a,c in product(range(56,64),range(1,16)):
        e = 2**a-c
        if e%6==1 and e%5:
            shifts.add((c,56+a%2-2*(c-1).bit_length()))
    print("Shifts for c",sorted(shifts))
    assert sorted(shifts)==[(1,57),(3,52),(7,51),(9,48),(13,49),(15,48)]
