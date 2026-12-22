"""The modulus-480 window and finite tests of the 7/4 comparison."""
from collections import Counter
stats = Counter()
O = [0,1,3,7,15,30,31,60,61,63,120,121,123,127]
rows = [(p+c,r) for p in O for c in (0,240) for r in range(1,7)
        if (p+c)//2 in O and (7*(p+c)+r)%32 == 0]
assert rows == [(123,3)]
assert (123*7+3)//32%15 == 12
for i in range(7):
    for j in range(3):
        assert (2**j*i*i+1)%7 and (i*i+2**j)%7
for w in range(5,18):
    W = 2**w
    U = 49*W//16
    for q in range(W+1,4*W,2):
        if 16*(q-U)**2 >= q+U:
            assert 16*(q-U)**2 > q+U
            stats['far'] += 1
            continue
        V = 7*2**(21+w-1)-q-U
        assert (V+q-3*W)%15 == 0
        if q%7 == 0 or (q+12-3*W)%15==0:
            stats['phase'] += 1
            continue
        p = 32*V//7
        assert p%240 not in O or p//2%240 not in O
        stats['window'] += 1
print(rows,dict(stats))
