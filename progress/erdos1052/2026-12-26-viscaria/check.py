"""Check the two linked binary searches with independent integer arithmetic."""

if not __debug__:
    raise SystemExit('Use python3 without -O')

R = {0,1,3,7}

def check(w,s):
    # The high digit at level j is the complement of j bits of r.
    # Generate all prefixes by their integer values, independently of the
    # counter used in the Lean recursion.
    seeds = [0]
    for j in range(1,w+1):
        seeds = [r for prev in seeds for r in (2*prev,2*prev+1)
                 if ((1<<j)-1-r)%15 in R]
    candidates = [r for r in seeds if r >= 2]
    starts = [r for r in candidates if (r+6)%15 in R]
    # For a fixed suffix a of d−1, the low suffix of Z is determined
    # uniquely by (1+a)(Z−r) = −2 modulo the current power of two.
    active = [(r,0) for r in starts]
    total = len(active)
    last = 0
    for i in range(1,s+1):
        m = 1<<i
        inv = pow(m,-1,15)
        nxt = []
        for r,prev in active:
            for a in (prev,prev+m//2):
                if a%min(m,8) != 0 or (-a*inv)%15 not in R:
                    continue
                z = (r-2*pow(a+1,-1,m))%m
                if ((r+6-z)*inv)%15 in R:
                    nxt.append((r,a))
        active = nxt
        total += len(active)
        if not active:
            break
        last = i
    print('Bits',w,s,'high leaves',len(seeds),'with excess at least two',len(candidates),
          'compatible starts',len(starts),'accepted low states',total,'last occupied level',last,'survivors',len(active))
    assert not active, active[:3]

for width,length in [(17,22),(21,28),(25,50)]:
    check(width,length)

def rounded(x):
    return x-(x-1)%4

for t in range(26,4097,4):
    width,length = (17,22) if t < 30 else (21,28) if t < 52 else (25,50)
    j = t-1-width
    a = max(j,t//2)
    assert j >= 2 and j%4 == 0 and length <= t-2 and a <= t-1
    k = max(t-29,rounded(t//2))
    assert rounded(a) == k and k < t-9
    if t <= 58:
        assert k == rounded(t//2)
    if t >= 58:
        assert k == t-29
print("All depth and rounding comparisons passed through t=4096")
