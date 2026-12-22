"""Regenerate the short cases from the unique odd root and check sample long lifts."""
def odd_root(B, q, bits):
    a = 1
    for i in range(1, bits):
        a += (a*a + B - a*q) & (1 << i)
    assert (a*a + B - a*q) % (1 << bits) == 0
    return a

def first_bad(z, limit):
    pos = 0
    steps = 0
    while pos < limit:
        steps += 1
        if z & 1:
            if (z & 15) != 15:
                assert pos + 4 <= limit
                return steps
            pos += 4
            z >>= 4
        else:
            pos += 1
            z >>= 1
    raise AssertionError("surviving prefix")

short = skips = peak = lifts = 0
for t in range(1, 17):
    B = 1 << (2*t-1)
    for r in range(-180, 181):
        q = B + (1 - (r << t))**2
        assert q < 65536 * B
        if q == 1 + B:
            assert r == 0 or (t, r) == (1, 1)
            skips += 1
            continue
        a = odd_root(B, q, 224)
        peak = max(peak, first_bad(a-1, 224))
        short += 1
assert (short, skips) == (5759, 17) and peak < 56
for t in range(3, 55):
    B = 1 << (2*t-1)
    for r in list(range(1, 182)) + [1 << k for k in range(8, 25)]:
        if 4*r*r >= 1 << t:
            continue
        k = (r & -r).bit_length()-1
        R = r >> k
        b = 1 << (t+k-1)
        S = 1 << (t-k)
        C = 4*b*B
        assert b*S == B and 4*R*R < S
        assert 4*b*b % (2*B) == 0
        Z = (b-R) + b*(S-3*R*R-1)
        E = (1-2*b*R)**2 + C*Z
        q = B + (1-(r << t))**2
        assert (E*E+B-E*q) % (2*C*B) == 0
        assert 0 <= Z < B and Z % 2
        assert (b-R) % 15 or (S-3*R*R-1) % 15
        plus = (1+2*b*R)**2
        assert (plus*plus+B-plus*(B+plus)) % C == 0
        assert ((plus-1)//(2*b*b)) % 8 == 2
        lifts += 1
print("Excluded by binary prefix", short, "by equality", skips, "longest prefix test", peak)
print("Pairs of long lifts checked", lifts)
