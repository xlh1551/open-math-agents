"""Independent forward check using modular inverses for the low bits."""
if not __debug__:
    raise SystemExit("Run without -O")

D = {0, 1, 3, 7}


def forward(w, length):
    # Grow the legal high prefixes first, independently of the low bits.
    # C_b is zero modulo 15 at both initial depths b.
    excesses = [0]
    for level in range(1, w + 1):
        excesses = [v for r in excesses for v in (2*r, 2*r+1)
                    if ((1 << level)-1-v) % 15 in D]
    current = [(r, 0) for r in excesses if r >= 2 and (r+6) % 15 in D]
    starts = len(current)
    for i in range(1, length + 1):
        step = 1 << i
        inv = pow(step, -1, 15)
        following = []
        for r, prev in current:
            for a in (prev, prev + step//2):
                if a % min(step, 8) or (-a*inv) % 15 not in D:
                    continue
                z = (r-2*pow(a+1, -1, step)) % step
                if ((r+6-z)*inv) % 15 in D:
                    following.append((r, a))
        current = following
    print("High bits", w, "low bits", length, "legal high leaves", len(excesses),
          "compatible starts", starts, "before the prime test", len(current))
    return current


short = forward(29, 60)
rs = sorted({r for r, a in short})
assert len(short) == 16 and rs == [281155584, 281156641, 504367104, 504368161]
for r in rs:
    for h in range(60):
        k = (32, 33, 49)[h % 3]
        p = (1 << k) + (r >> (61-k))
        assert p % 7 == pow(2, h+k, 7)
print("Excluded all four excesses at t=62 for all 60 height residues")


long = forward(37, 62)
assert len(long) == 224
for r, a in long:
    # For each possible residue of the complete A, extend a by a
    # whole number of 62-bit blocks and inspect the shifted quotients.
    for q in range(7):
        representative = a + (q << 62)
        assert any((representative >> i) % 7 == 6 for i in range(63))
print("All 224 suffixes fail for every extension modulo 7")


def rounded(x):
    return x - (x-1) % 4


for t in range(26, 10001, 4):
    k = max(t-41, rounded(t//2))
    old = max(t-29, rounded(t//2))
    if t < 62:
        assert k == old
    elif t == 62:
        assert k == rounded(32) == 29
    else:
        assert (t-38) % 4 == 0 and 62 <= t-2
        assert k == rounded(max(t-38, t//2))
    if t <= 82:
        assert k == rounded(t//2)
    if t >= 82:
        assert k == t-41 and old-k == 12
print("All rounding and coverage comparisons passed through t=10000")
