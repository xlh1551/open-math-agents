"""Check divisibility and shifts for the low prefix without any floating point."""
assert all(any((b+2**i)%11==0 for i in range(10)) for b in range(1,11))
assert not all(any((b+2**i)%11==0 for i in range(9)) for b in range(1,11))
R = {0,1,3,7}
assert [v for v in (1,2) if v%15 in R] == [1]
for a in (16,20,60,1260):
    for t in (3,7,8):
        for m in (2*a,2*a+7,3*a):
            u = m+1-t
            for y in (15,30,165,1485):
                B = 2**(a+2-t)*y
                assert B%15==0 and B%512==0
                # A word with a 1 at the first position after the cut.
                tail = (1<<(m-a-2)) + 97
                value = (y<<u)+tail
                assert value>>(m-a-1)==B
                for i in (0,1,4,8,13,a-1):
                    v = tail>>(m-a-i-1)
                    cut = value>>(m-a-i-1)
                    assert cut == (B<<i)+v
                    assert cut%15 == v%15
                    if B%11==0:
                        assert (cut+1)%11 == (v+1)%11
print("Checked the 11-cycle, first excess and shifted low prefixes")
