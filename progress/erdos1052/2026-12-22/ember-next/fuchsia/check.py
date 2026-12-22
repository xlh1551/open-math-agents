"""Check the residues and divisions in the complementary binary word."""
def val(a):
    assert a > 0
    return (a & -a).bit_length() - 1


cases = cuts = phases = 0
for j in range(4):
    for u in (1, 3):
        for h in (1, 5, 9):
            w = j + u - 2*h
            W = pow(2, w, 15)
            z = 2*W*((1 << h)-1) % 15
            assert z == 2*W % 15
            q = W+z
            assert q % 3 == 0
            if (q-1-(1 << u)*((1 << j)-1)**2) % 15:
                continue
            assert j % 2 and w % 2 == 0
            assert z != 4
            phases += 1

for v in range(4, 49, 4):
    for L in range(v+1, v+29, 4):
        for i in range(1, 42, 4):
            for f in (1, 3, 7, 11, 33, 97, 513, 1537):
                s = 1 + (f << i)
                z = 1 + (1 << v) + (s << L)
                for pad in (0, 1, 2, 9, 23):
                    w = (z*z).bit_length()+pad
                    Y = (62 << w)-z
                    assert 2*(L+i) < w and Y > 0
                    cases += 1
                    for p, a in ((L, s), (L+i, f)):
                        y = Y >> p
                        assert not y % 2
                        assert (y+1+a) % (1 << (w-p)) == 0
                        if a > 1:
                            t = val(a-1)
                            assert 2*(p+t) < w
                            assert val(y+2) == t
                            assert (y >> t)+1+(a-1 >> t) == 62 << (w-p-t)
                        cuts += 1
assert phases and cases and cuts
print(phases, "compatible phases,", cases, "constructed gaps,", cuts, "word cuts")
