"""Independent integer checks for the short table and both signs of the long lift."""


def root(B, q, bits):
    # The odd root has odd derivative since q is odd.
    d = 1
    for i in range(1, bits):
        if (d*d + B - d*q) >> i & 1:
            d |= 1 << i
    assert (d*d + B - d*q) % (1 << bits) == 0
    return d


def bad_step(word, bits):
    i = 0
    steps = 0
    while i + 4 <= bits:
        steps += 1
        if word >> i & 1:
            if word >> i & 15 != 15:
                return steps
            i += 4
        else:
            i += 1
    raise AssertionError("surviving prefix")


def table():
    peak = count = 0
    for t in range(1, 10):
        B = 2**(2*t - 1)
        for r in range(-511, 512):
            if abs(r) <= 180:
                continue
            q = B + (1 - 2**t*r)**2
            assert q != B + 1
            assert q <= 8*65536*B
            d = root(B, q, 224)
            peak = max(peak, bad_step(d - 1, 224))
            count += 1
    assert count == 5958 and peak < 56
    return count, peak


def valuation(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def lifts():
    counts = [0]*3
    short = long = 0
    for t in range(2, 31):
        u = 2*t - 1
        B = 1 << u
        for k in range(t-1):
            x, y = t+k-1, t-k
            b, S = 1 << x, 1 << y
            assert b*S == B and S <= 2*b
            bits = x + 2*u + 3
            for W in range(1, min(S//2, 64), 2):
                for sign in (-1, 1):
                    q = B + (1 + sign*2*b*W)**2
                    P = b + sign*W
                    U = P + b*(W*W-1)
                    assert q == B+1+4*b*U
                    d = root(B, q, bits) + (1 << bits)
                    Y = (d-1)//(4*b)
                    Z = (Y-U)//B
                    assert d == 1+4*b*Y and Y == U+B*Z
                    assert (Z*d-Y) % (2*B) == 0
                    F = W*W-1+S*Z
                    A = W*W-1+S*P
                    assert Y == P+b*F and F % 4 == 0 and A < 3*B
                    assert (F+B*(1+3*W*W)-A-B*S) % (2*B*S) == 0
                    assert (F-A) % (4*B) == 0
                    counts[A//B] += 1
                    V = (F-A)//(4*B)
                    assert (4*V+1+3*W*W-S) % (2*S) == 0
                    if P % 15 or A % 15:
                        continue
                    assert y % 2 == 1 and W*W % 15 == 1
                    r = valuation(Y+1)
                    if r % 4:
                        continue
                    if r+2 <= y:
                        assert valuation(V+1) == r-1
                        short += 1
                    else:
                        assert W == 1 and valuation(V+1) == y-2
                        long += 1
                    assert valuation(V+1) % 4
    assert all(counts) and short and long
    return counts, short, long


if __name__ == "__main__":
    print("Additional table cases and maximum failed step", table())
    print("Lift counts by quotient, short runs, long runs", lifts())
