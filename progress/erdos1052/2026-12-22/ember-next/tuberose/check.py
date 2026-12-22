"""Arithmetic tests for the scale estimate and growth bound."""

assert (13_800_000*2**23)**18 < 2**841
assert 40**18 <= 2**5*33**18
assert 13_500_000 + 18*16_384 <= 13_800_000
checks = 0
for r in range(501):
    for excess in [0, 1, 16_384, 16_385, 10**6, 2**120]:
        K = 13_500_000 + 18*excess
        assert 33**r*(18*r+K) <= K*40**r
        checks += 1
print(checks, "growth tests")

cubes = limits = 0
for q in range(3, 240, 2):
    m = q.bit_length()
    for ell in range(1, q+1):
        lam = (1 << ell)-1
        if lam % q:
            continue
        power = lam**3
        n = 0
        while power % q**(n+2) == 0:
            n += 1
            cubes += 1
            for extra in [0, 1, 5, 20, 1000]:
                L = m+extra
                assert (3*n+3)*(L+5) <= 9*ell*(extra+7)
                for H in (10, 12, 60, 10**6):
                    w = (3*n+3)*(L+5)*H + 2**26*ell + 12
                    s = 2*w//H
                    assert s <= ell*(18*extra+13_500_000)
                    limits += 1
print(cubes, "cubic divisibilities and", limits, "boundary tests")
assert cubes and limits

rows = 0
for b in range(301):
    for excess in [0, 1, 16_384, 16_385, 10**6, 2**120]:
        L = b+excess
        r = max(0, (excess-1).bit_length()-14)
        assert excess <= 16_384*2**r
        cap = (13_500_000 + 18*excess)*2**23*40**b // 33**b
        assert 18*(cap.bit_length()-1) <= 840+5*b+18*r
        rows += 1
print(rows, "integer logarithm tests")
