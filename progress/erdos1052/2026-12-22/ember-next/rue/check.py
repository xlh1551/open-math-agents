"""Independent arithmetic tests of the positive sign and excluded words."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def allowed(word):
    return all(len(group) % 4 == 0 for group in word.split("0")[1:-1])


def window_check(Q, d, w):
    assert Q*d % (1<<w) == 1
    m = Q.bit_length()
    seen = set()
    states = set()
    for i in range(1, w-m+1):
        a = (d-1) % (1<<i) + 1
        z, rem = divmod(Q*a-1, 1<<i)
        y = ((d-1)>>i) % (1<<m)
        assert rem == 0 and 0 <= z < Q and (Q*y+z)%(1<<m) == 0
        assert z not in states and y not in seen
        states.add(z)
        seen.add(y)
    return len(seen)


cs = range(1, 16, 2)
blocks = [1023-1024//c for c in cs[1:]]
assert blocks == [682, 819, 877, 910, 930, 945, 955]
assert all(not allowed(f"{x:010b}") for x in blocks)
print("Forbidden windows", [f"{x:010b}" for x in blocks])

tests = windows = cases = 0
for c in cs:
    for r in range(16,23,2 if c==1 else 1):
        for E in range(3, 2**(r-14)+1, 2):
            Q = c*2**r-E
            w = 2*r+29
            p = 1
            for l in range(1, w):
                tests += 1
                p = 2*p%Q
                if p == 1:
                    w = l
                    break
            d = pow(Q, -1, 1<<w)
            windows += window_check(Q, d, w)
            cases += 1
print(cases, "positive inverses,", tests, "short-period tests,", windows, "distinct-window checks")

# Use actual periods, even when they are long.
checked = set()
examples = 0
for c in cs:
    r = 18
    for E in range(3,17,2):
        Q = c*(1<<r)-E
        p = 1
        for l in range(1, Q+1):
            p = (p*2)%Q
            if p == 1:
                break
        assert p == 1
        T = l-r
        F, rem = divmod((1<<l)-1,Q)
        assert rem == 0 and T >= 10 and F > 2**14
        assert (1<<T) < c*F and 16384*c*F < (16384<<T)+F
        d = (1<<l)-F
        assert d*Q%(1<<(l+1)) == 1
        if c == 1:
            assert ((d-1)>>T)+2 == 1<<r and (r-1)%4 != 0
        else:
            assert ((d-1)>>(T-10))%1024 == 1023-1024//c
        assert not allowed(f"{d-1:0{l+1}b}")
        checked.add(c)
        examples += 1
assert checked == set(cs)
print(examples, "periods checked for all eight odd offsets")
for b in range(10001):
    a = (5*b+492)//18
    assert 5*b+475 <= 18*a < 5*b+493
print("10001 thresholds checked")
