"""Exact fourth-moment, moving-window and overshoot checks, outside the Lean proof."""
from fractions import Fraction as F

def moments(n):
    sig = [F(0) for _ in range(n+1)]
    for d in range(1,n+1):
        v = F(1,d)
        for m in range(d,n+1,d):
            sig[m] += v
    total = F(0)
    for m in range(1,n+1):
        total += sig[m]**4
        assert total <= 384*m
    for t in range(1,n//6+1):
        a = sorted((sig[6*abs(g-4)]**2 for g in range(3,t+1,2)), reverse=True)
        # The largest weighted sum at fixed cardinality is the descending prefix.
        s = F(0)
        for i,v in enumerate(a,1):
            s += v
            assert s*s <= 4608*t*i
            assert (1+64*s)**2 <= (1<<26)*t*i
    return n,n//6

def series(n):
    H = 0
    T = [0]*4
    for m in range(1,n+1):
        H += F(1,m)
        for k in range(4):
            T[k] += H**k/(m*m)
        assert T[0] <= 2 and T[3] <= 96
        for k in range(1,4):
            assert T[k] <= 2*k*T[k-1]
    return n

def blocks():
    for t in range(504,4097):
        s = t//2
        assert 6*s*t*(2**s) <= 2**t
        assert 4*(6*s*t) <= 48*s*(s+1)
        assert 2**(t+2)-2**(s+1) <= 4*2**t
    for s in range(12,513):
        for w in {0,1,2,s//7,s//2,s-12,s,s+25}:
            edge = {max(s-12-i,0) for i in range(w)}
            assert len(edge) <= w
            for g in range(3,s+1,2):
                assert (g in edge) == (0 < s-11-g <= w)
    return 4097-504,513-12

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Fourth moments and extremal gap sets",moments(3072))
    print("Harmonic recurrences",series(384))
    print("Dyadic cutoffs and edge scales",blocks())
