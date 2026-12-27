"""Exact numerical checks for the selected outside roots at cost ten."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions")

Q = 90000
assert 2**34 < 11**10 <= 79**10 < 2**64
assert 64 - 5 == 59 and 2**64*Q**59 <= 2**1045 < 17**256 < 11**512
assert 11**2 + 1 == 2*61 and 61+1 == 2*31
assert (31+1)*(61+1) == 2**6*31
assert Q % 6 != 1 and 61 < Q
tail = 1-F(5,Q)
assert 0 < tail <= (1-F(1,Q))**5 < 1
for t, count in [(41,576),(53,583)]:
    S = (11,17,19,t,79)
    assert len(set(S)) == 5 and all(x**256 > 2**1045 for x in S[1:])
    products = [prod(v) for v in combinations_with_replacement(S,10)]
    assert len(products) == len(set(products)) == 1001
    candidates = 0
    for M in products:
        m = M.bit_length()
        assert 35 <= m <= 64 and M < 2**m < 2*M
        r = F(2**(m+1),3*M)
        if r < 1:
            candidates += 1
            # At e = m-1 the binary correction is largest for this m.
            assert r <= r*(1+F(1,2**(m-1))) <= r*(1+F(1,2**30))
    assert candidates == count
    print("support",t,"products",len(products),"with binary ratio below one",candidates)

powers = [F(13000,12999)**i for i in range(65)]
for case,j,dropped,d in [("low",2,True,15),("middle",6,True,15),("high",6,False,10)]:
    chosen = 4 if dropped else 5
    assert d == 5 + chosen + 6*int(dropped)
    pair = F(31*61,32*62) if dropped else F(1)
    upper = F(2,3)*(1+F(1,2**30))*(1+F(1,11**j))*(1+F(1,17**8))**4
    assert 0 < upper < tail*pair <= 1
    for m in range(35,65):
        for v in range(m-d+1):
            assert powers[d]*powers[v]*upper <= powers[m]*upper
    print(case,"selected",chosen,"reserve",d,"tail times pair",tail*pair)
from itertools import combinations
Y = {7:F(6429641,8000000),31:F(7608879,8000000),127:F(126995749,128000000)}
for b in (True,False):
    allowed = (7,127) if b else (7,31,127)
    floor = prod(Y[q] for q in allowed)*F(2047618421,2048000000)*F(49151,49152)
    subsets = 0
    for k in range(len(allowed)+1):
        for C in combinations(allowed,k):
            z = prod(Y[q] for q in C)
            assert 0 < floor <= z <= 1
            assert all(q+1 == 2**{7:3,31:5,127:7}[q] for q in C)
            assert floor/z == prod(Y[q] for q in allowed if q not in C)*F(2047618421,2048000000)*F(49151,49152)
            subsets += 1
    assert subsets == 2**len(allowed)
    print("b",b,"outside subsets",subsets)
