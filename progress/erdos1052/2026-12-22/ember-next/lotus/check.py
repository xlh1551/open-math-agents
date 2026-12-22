"""Independent finite checks of the arithmetic used in Lotus."""
from math import isqrt, prod
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without -O")

def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))

primes = [p for p in range(2, 257) if prime(p)]
Q = prod(p for p in primes if p % 4 == 3)
E = 243 * Q * 2**322 + 1
text = Path("LotusExample.lean").read_text()
assert E == int(re.search(r"def lotusE : ℕ := (\d+)", text)[1])
assert Q == int(re.search(r"kerriaQ 256=(\d+)", text)[1])
assert E.bit_length() == 512 and E % 6 == 1
assert 243*Q % 2 and 243*Q < 2**322 and E < 2**644
assert pow(13, (E-1)//2, E) == E-1
assert (E-1) % (16*Q) == 0 and 52*256 + 225 <= E
assert 4*256 + 5 == 2*(E.bit_length()-1) + 7 == 1029
print("512-bit Proth certificate and height constants verified")

count = 0
for y in range(9, 257):
    P = prod(p for p in primes if p <= y)
    Q = prod(p for p in primes if p <= y and p % 4 == 3)
    e = 80*P + 1
    assert 52*y + 225 <= e < 2**(2*y+7)
    assert (e-1) % (16*Q) == 0
    assert 2*(e.bit_length()-1) <= 4*y+12
    count += 1
print(count, "primorial estimates verified")

count = 0
for h in range(5, 12001, 4):
    if not prime(h):
        continue
    for b in range(3, (h-43)//12+1, 4):
        e = 4*(h+b)+1
        assert 3*e+40 <= 13*h and e%16 == 1
        p = next(p for p in range(3, b+1, 4) if b%p == 0 and prime(p))
        assert (e-1)%p and 4*h+4*p+1 <= e
        count += 1
print(count, "missing prime cases verified")
