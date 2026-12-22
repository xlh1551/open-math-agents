"""Checks of the paired search and the two modular lifts."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")
from math import gcd
def check(delta,a=15,b=16,c=0,d=2,h=0):
    global calls, peak
    assert h < 60
    calls += 1
    peak = max(peak,h)
    if (a*a+(1<<delta)-c-1)%gcd(b,d):
        return
    if b<=d:
        check(delta,a,2*b,c,d,h+1)
        check(delta,a+15*b,16*b,c,d,h+1)
    else:
        check(delta,a,b,c,2*d,h+1)
        check(delta,a,b,c+15*d,16*d,h+1)
calls=peak=0
for delta in range(1,16,2):
    check(delta)
print(calls,"prefix pairs, greatest depth",peak)
assert (calls,peak)==(1202,58)
low = high = 0
for i in range(9, 52):
    n = 1 << i
    for z in sorted(set([1, 3, 5, 7, 9, 15, 17, 31, 33, 127, n//2-1, n-3, n-1])):
        q = 1+n*z
        for x in range(1, 16, 2):
            B = n*n*(1<<x)
            d = (1+B)*pow(q, -1, n**3) % (n**3)
            assert (B*d*d+1-d*q)%(n**3) == 0
            Y = (d-1)//n
            T = Y//n
            assert (d-1)%n == 0 and Y%2 == 1 and T%2 == 0
            assert (Y*Y+(1<<x)-T-1)%n == 0
            low += 1
        for u in range(i+7,2*i,2):
            B = 1 << u
            if 128*q >= B:
                continue
            M = 4*n*n
            d = (1+B)*pow(q, -1, M) % M
            assert (B*d*d+1-d*q)%M == 0
            assert d == 1+B-(q-1)+n*n
            assert ((d-1) >> (2*i-1))%8 == 2
            high += 1
print(low, "paired lifts and", high, "isolated-bit lifts")
for s in range(8224, 8288):
    w=(s+1)//2
    for u in range(s+1,s+18):
        if u%2 == 0:
            continue
        for i in range(w+1,w+48):
            assert (u+s-12)//2 <= 2*i
            assert u<2*i or u-2*i in range(1,16,2)
print("Width and parity checks passed")
