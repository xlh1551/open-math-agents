"""Small modular tests of the negative representative inequality."""
def ivy(z):
    while z:
        if z % 2 == 0:
            z //= 2
        elif z % 16 == 15:
            z //= 16
        else:
            return False
    return True

checked = eligible = isolated = 0
for u in range(3, 20, 2):
    Y = 1 << u
    for q in range(1, min(Y, 40000), 2):
        if q%3 == 2:
            continue
        d = (Y+1)*pow(q, -1, 2*Y) % (2*Y)
        assert (d*q-Y*d*d-1)%(2*Y) == 0
        ok = ivy(d-1)
        for w in range(u//2+1, u+1):
            A = -d % (1 << w)
            B = A*(2+A*q)
            assert (d+B-Y) % (2*Y) == 0
            checked += 1
            if B < Y:
                isolated += 1
                assert not ok
            if ok:
                eligible += 1
                assert Y <= B
                p = (A-1).bit_length()
                for g in range(3, 20, 2):
                    m = (u+g)//2
                    if q+2 < (1 << m):
                        assert u < 4*p+g and w < 3*p+g
assert isolated and eligible
print(checked, "inverse checks,", isolated, "small representatives rejected,", eligible, "Ivy cases")
