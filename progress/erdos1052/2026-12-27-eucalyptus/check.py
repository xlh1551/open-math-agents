"""Recompute the five lifts, the modular obstruction and the two size tests."""
import math
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root = Path(__file__).resolve().parent
levels = (root / "EucalyptusLevels.lean").read_text()
bound = (root / "EucalyptusBound.lean").read_text()
complete = (root / "EucalyptusComplete.lean").read_text()

def prime(q):
    return q > 1 and all(q % d for d in range(2, math.isqrt(q)+1))

certs = re.findall(
    r"theorem euc_prime(\d+) : Nat.Prime (\d+) := by\s+"
    r"apply FermatIndexClosure.prime_certificate \(a := (\d+)\) \(fuel := (\d+)\)\s+"
    r"\(fs := \[(.*?)\]\)", levels)
assert len(certs) == 5
primes = set()
for name, q, a, fuel, factors in certs:
    assert name == q
    q, a, fuel = int(q), int(a), int(fuel)
    assert prime(q) and fuel == q.bit_length()
    fs = [(int(p), int(k)) for p, k in re.findall(r"\((\d+),(\d+)\)", factors)]
    assert math.prod(p**k for p, k in fs) == q-1
    assert pow(a, q-1, q) == 1
    assert all(prime(p) and pow(a, (q-1)//p, q) != 1 for p, _ in fs)
    primes.add(q)
assert primes == {497221633, 2752513, 1376257, 983826433, 786433}
lifts = [(int(e), int(q)) for q, e in re.findall(r": (\d+) ∣ 53\^(\d+)\+1", levels)]
assert lifts == [(2**(j+13), q) for j, q in enumerate(
    [497221633, 65537, 2752513, 983826433, 786433])]
for e, q in lifts:
    assert pow(53, e, q) == q-1
    assert (53**e+1) % q == 0
    print("exponent", e, "witness", q)

assert (497221633+1) % 7 == (13+1) % 7 == 0
assert (2752513+1) % 1376257 == 0
assert (1376257+1) % 13 == (103+1) % 13 == 0
for q, bad in [(53**16384, 65537), (983826433, 173), (786433, 35747)]:
    assert (q+1) % bad == 0 and bad % 3 == 2
    assert math.gcd(bad, 2*11*17*19*41*53*79) == 1
for q in (17, 19, 53, 79):
    assert pow(11, 624, q) == 1
    assert all(pow(11, j, q) != q-1 for j in range(2, 624, 4))

assert "262144 ∣ n.factorization 53" in levels
assert "1441792 < (4 + m + h * (m - (5 + P.card))) * 2^P.card" in bound
assert 53**262144 >= 2**1441792 and 53**2 > 2**11
assert (79**22).bit_length() == 139
for h, target in [(40, 9), (21, 10)]:
    assert f"{target} ≤ (eucBig n S {h}).card" in complete
    rows = [(4+m+h*(m-5-u))*2**u for u in range(target) for m in range(5+u, 140)]
    assert max(rows) <= 1441792
    print("cutoff 2^"+str(h), "minimum", target, "worst exponent", max(rows),
          "gap", 1441792-max(rows))
