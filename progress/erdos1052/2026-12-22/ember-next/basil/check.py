"""Reconstruct the trial table and independently check the remaining heights."""
from pathlib import Path
from math import isqrt
import re
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

limit = 2_000_000
sieve = bytearray([1])*(limit+1)
sieve[:2] = bytes(2)
for p in range(2, isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit-p*p)//p+1)
primes = [p for p in range(2,limit+1) if sieve[p]]
large = {23993:4585110287,25913:148844273}


def witness(h):
    if not sieve[h]:
        return 3, next(p for p in primes if h%p == 0)
    for p in primes:
        t = pow(2,h,p)
        if t == 1:
            return 0,p
        if (2*t-3)%p == 0:
            return 1,p
        if (4*t-7)%p == 0:
            return 2,p
    if h in large:
        return 0,large[h]
    return 5,0


def test_parent(h):
    # For p=2^b-3, fold each high b-bit block using 2^b = 3 mod p.
    b = h+1
    mask = (1<<b)-1
    p = mask-2
    x = 2
    for _ in range(b):
        y = x*x
        x = ((y&mask)+3*(y>>b))%p
    assert x != 16
    return x%1000003


packed = 0
heights = [h for h in range(16385,32769) if h%60 in (41,53)]
assert len(heights) == 546
assert sum(sieve[h] for h in heights) == 200
assert sum(sieve[h] and sieve[4*h-1] for h in heights) == 61
special = []
for z,h in enumerate(heights):
    assert h == 16421+60*(z//2)+12*(z%2)
    k,p = witness(h)
    if k == 5:
        special.append(h)
    else:
        n = [2**h-1,2**(h+1)-3,2**(h+2)-7,h][k]
        assert 1<p<n and n%p == 0
    assert p < 2**33
    packed |= (k*2**33+p) << (36*z)
print("Checked rows, prime heights, and remaining cases",len(heights),200,special,flush=True)
if sys.argv[1:] == ["--generate"]:
    print(hex(packed),flush=True)
else:
    source=Path("BasilTable.lean").read_text()
    assert hex(packed) == re.search(r"def basilPacked : ℕ := (0x[0-9a-f]+)",source)[1]
    for h in special:
        x = test_parent(h)
        assert x != 16
        print(h,x,flush=True)
