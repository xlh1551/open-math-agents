"""Check admissible prefixes via odd roots, including the limiting inverse."""
def lift(B, q, bits):
    a = 1
    for i in range(1, bits):
        a += (B*a*a + 1 - a*q) & (1 << i)
    assert (B*a*a + 1 - a*q) % (1 << bits) == 0
    return a

def bad_index(word, width):
    pos = 0
    for k in range(1, width+1):
        if (word >> pos) & 1:
            if (word >> pos) & 15 != 15:
                assert pos+4 <= width
                return k, pos+4
            pos += 4
        else:
            pos += 1
    raise AssertionError("surviving prefix")

short = skips = 0
peak = (0, 0)
for v in range(29):
    B = 1 << (2*v+1)
    for r in range(-180, 181):
        q = 1 + 2*((1 << v)-r)**2
        assert q < max(524599, 2*B)
        if q == 1 + B:
            assert r in (0, 2 << v)
            skips += 1
            continue
        a = lift(B, q, 168)
        peak = max(peak, bad_index(a-1, 168))
        short += 1
assert short + skips == 29*361 and peak[0] < 42
print("Finite quotient tests", short, "equalities", skips, "peak", peak)

marks = []
for r in range(1, 181):
    a = pow(1+2*r*r, -1, 1 << 31)
    marks.append(bad_index(a-1, 31))
    for v in (29, 30, 31, 64, 127):
        for s in (r, -r):
            q = 1 + 2*((1 << v)-s)**2
            assert lift(1 << (2*v+1), q, 31) == a
assert max(marks)[0] < 20
print("Limiting roots", len(marks), "peak", max(marks), "largest width", max(y for _, y in marks))
wraps = 0
for s in range(19, 53):
    for u in range(s, s+3):
        if not u%2:
            continue
        v = u//2
        for r in range(-180, 181):
            Q = 1 + 2*((1 << v)-r)**2
            assert Q < 6 << s
            if u == s:
                assert Q < 2 << s
            for e8 in (1, 3, 5, 7):
                for k in range(1, 6):
                    if (Q - e8*k)%8 == 1:
                        assert k == 2 and e8%4 == 1 and r%2 == 1
                        wraps += 1
print("Allowed shift tests", wraps)
