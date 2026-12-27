"""Independent integer checks of the Digitalis constants and shift chains."""
from fractions import Fraction as F
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions")
chains={
    19: [(2191178753,), (18433,709,5), (286721,), (3141385388033,)],
    53: [(25601,), (268662329640961,692068381,71), (25995071489,), (6279254532097,6761)],
    79: [(3259445249,), (1652737,71), (4476929,)]
}
for s,paths in chains.items():
    for i,path in enumerate(paths):
        assert (s**(512<<i)+1)%path[0]==0
        assert all((a+1)%b==0 for a,b in zip(path,path[1:]))
        assert path[-1]%6==5 and path[-1]>1
    print(s,"levels checked",len(paths))
    # The Lean modules also certify primality of the intermediate vertices.

L=[37,157,241,373,577,1801,3001,4597,22153,57037]
cp=prod((q+255)//256 for q in L)
assert cp==201149568<=2**30
assert 58000<256**2
assert 256*2**32==256**5
assert all(max(256,q)<=256*((q+255)//256) for q in L)
print("correction product",cp)

for b in (True,False):
    H=17**512*19**8192*53**8192*79**4096*(1 if b else 11**2048)
    low=108544 if b else 114688
    lim=410 if b else 442
    assert H>2**low>(16*2**610)**128
    for v in range(50):
        assert 2**(62-v)*121*256**v*2**30<=2**lim*(2**32 if b else 1)
    assert (16*2**lim)**256 < 2**low
    Lcount=4 if b else 5
    assert 9-Lcount==(5 if b else 4)
    print("exponent at 11", "two" if b else "multiple of four",
          "height bits", H.bit_length(),"upper exponent if at most eight", (lim+4)*256)
    assert (F(251329,251314)**(9-Lcount))>1
