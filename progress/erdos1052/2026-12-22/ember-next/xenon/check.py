"""Arithmetic checks independent of Xenon Lean proofs. No five-prime witnesses assumed."""
import family
from functools import cache

if not __debug__:
    raise SystemExit("Enable assertions")

@cache
def ivy(m):
    if m <= 3:
        return frozenset(range(1<<m))
    return frozenset(2*x for x in ivy(m-1)) | frozenset(16*x+15 for x in ivy(m-4))

def K(e,u):
    t = 2 + 14 * 2**(e%4) + (2**(e%8//2) + (14 if e%8 in (1,7) else 1))*2**((u%8+3)//2)
    return ((e%120)**3*(90+16*t))%120

rows = second = 0
for e in range(1,120,6):
    if e%5 == 0:
        continue
    row = []
    for u in (1,3,5,7):
        chi = 1 if e%8 in (1,7) else -1
        k = K(e,u)
        rhs = 2-2**e+(2**(e//2)-chi)*2**((u+3)//2)
        assert [a for a in range(120) if (a*e)%8==2 and (a*e-rhs)%15==0] == [k]
        assert all(K(e+120*i,u+8*j)==k for i in range(8) for j in range(8))
        if k<=17:
            assert ((k==6 and (e,u) in ((91,1),(43,3),(67,5))) or
                    (k==10 and e%8==5 and u%4==3) or (k==14 and e==7 and u==7))
        if k<=68:
            second += 1
        row.append(k)
        rows += 1
    print(e,*row)
print("CRT cells, cells with k <= 68",rows,second)
assert [x for x in ivy(8) if x%32==16] == [240]
hits = set()
for e in range(1920):
    if e%240 not in (163,211):
        continue
    for u in (1,3,5,7):
        k=K(e,u)
        if k>17:
            continue
        q=(3-e*k)%256
        d=pow(q,-1,256)
        if d-1 in ivy(8):
            hits.add((e%128,e%240,u,k,q,d))
assert hits == {(83,211,1,6,17,241),(83,163,3,6,17,241)}
print("Endpoint residue tuples",sorted(hits))
