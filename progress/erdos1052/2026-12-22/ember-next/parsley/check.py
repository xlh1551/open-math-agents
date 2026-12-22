"""Finite arithmetic checks for the Parsley inequalities."""
if not __debug__:
    raise SystemExit("Run without -O")

def lift(p):
    return 9*((p+5)//4)*p

for p in range(2, 100001):
    a = max(p,225)
    K = 29*a*a//12
    assert 10*lift(p) <= 23*a*a
    assert 21*lift(p) <= 20*K
    assert 8*a+120 <= K
    assert K*(3*K+1) <= 18*a**4
    if p < 23:
        slope = 4*lift(p)+1
        assert slope*(3*slope+1) <= 18*a**4
print(99999, "coefficient cases")

for s in range(32, 4097):
    assert 10*(26*s+3) <= 261*s
    assert 23*(26*s+3) <= 620*s
    assert s < 33 or (62*s)**3 < 2**s
    assert s < 40 or (9*(s-12))**5 < 2**s
assert 1777**5 >= 2**40 and 1777*1987**2 >= 2**32
assert 62*32 < 1987
assert (62*32)**3 >= 2**32 and (9*(39-12))**5 >= 2**39
print(4065, "exponent sizes and lower endpoints checked")
