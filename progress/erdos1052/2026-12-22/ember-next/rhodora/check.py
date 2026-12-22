"""Exact integer comparison of the two rounded excesses."""
tested = 0
near = 0
for a in range(2, 14):
    i = a-1
    T = 1 << (a+i-1)
    for U in range(1 << i):
        for p in (4*T+2*U,4*T+2*U+1):
            lo = p*p//(16*T)
            hi = ((p+1)**2-1)//(16*T)
            assert T+U <= lo <= hi <= T+U+1
            near += (hi == T+U+1)
            tested += 1
print(tested, "prefixes at the last valid depth,",near,"with the extra unit possible")
for a in (4, 8, 16, 32):
    for i in (0, 1, a//2, a-1):
        T = 1 << (a+i-1)
        assert (1 << i)**2 <= 4*T
        for U in {0, 2**i-1, 2**(i//2)-1}:
            assert (4*T+2*U)**2 >= 16*T*(T+U)
            assert (4*T+2*U+2)**2 <= 16*T*(T+U+2)
