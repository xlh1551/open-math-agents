"""Independent finite tests for negative inverses and sampled binary windows."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")

def words(bits):
    if bits == 0:
        yield 0
        return
    for x in words(bits-1):
        yield 2*x
    if bits >= 4:
        for x in words(bits-4):
            yield 16*x+15

states = periods = windows = nonempty = 0
for w in range(3, 37):
    M = 2**w
    for x in words(w-3):
        d = 8*x+1
        Q = -pow(d,-1,M) % M
        assert d%8 == 1 and Q%8 == 7 and (Q*d+1)%M == 0
        states += 1
        rpow = 1
        for r in range(1, w-1):
            rpow = 2*rpow % Q
            assert rpow != 1
            periods += 1
        m = Q.bit_length()
        seen = set()
        for i in range(1,w-m+1):
            a = d%(2**i)
            z, rem = divmod(Q*a+1,2**i)
            y = (d-1)//(2**i) % (2**m)
            assert rem == 0 and 0 < z <= Q and (Q*y+z)%(2**m) == 0
            assert y not in seen
            seen.add(y)
            windows += 1
        nonempty += len(seen) >= 2
        assert 33**m*w <= 33**m*m + 2**23*40**m
print(states, "inverses,", periods, "period tests,", windows, "windows,", nonempty, "multi-window cases")
assert 40**18 <= 32*33**18
for m in range(1025):
    assert 33**m*m <= 8*40**m
    s = 2*(m+(2**23*40**m)//33**m)
    assert 18*(s.bit_length()-1) <= 450+5*m
for L in range(41):
    for b in range(101):
        a = (5*(b+L)+472)//18
        assert 5*(b+L)+455 <= 18*a < 5*(b+L)+473
print("1025 growth bounds and 4141 thresholds checked")
