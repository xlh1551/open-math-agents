"""Sanity checks for the divisor and rounding estimates. Run with assertions."""
from math import isqrt
if not __debug__:
    raise SystemExit("Enable assertions")
limit = 25000
tau = [0]*(limit+1)
for d in range(1,limit+1):
    for n in range(d,limit+1,d):
        tau[n] += 1
for n in range(1,limit+1):
    count = sum(2 for x in range(1,isqrt(n)+1) if n%x == 0)
    assert tau[n] == count - (isqrt(n)**2 == n)
for h in range(1,10):
    losses = (h+4)*h*2**h
    for n in range(1,limit+1):
        assert (tau[n]**h-1).bit_length() <= losses+n.bit_length()
        assert (tau[n]**h-1)>>losses < n
    for j in range(0,1500):
        assert (j+1)**h <= 2**((h+4)*h+j)
        assert (j+1)**h <= 2**(j*h)
assert 40**864 <= 33**864*2**240
cases = wide = gap = 0
for w in range(1025):
    v = w+1
    A = 5*v//2
    for a in range(A+1):
        t = v+2*a+2
        K = v+a+4
        assert v+t+240*K <= 847*v+962
        assert (v+1)*(a+1) <= 3*(v+1)**2
        cases += 1
    for r in range((5*w+6)//3+1):
        assert r <= A and 3*r-12 <= 2*A
        wide += 1
    for r in range(2*w+1):
        assert r <= A and 3*r+4-w <= 2*A
        gap += 1
print("Exact divisor counts",limit)
print("Power and rounding checks",cases,wide,gap)
