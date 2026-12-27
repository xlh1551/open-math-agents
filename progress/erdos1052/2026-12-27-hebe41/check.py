"""Independently check the finite inequalities and modular cases of Hebe41."""
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("Enable assertions")
S = (11, 17, 19, 41, 79)
H = 2**20
assert 2 * 79**13 < 2**83
assert 82 * 2**82 < 2**89 and 89 * 2**82 < 2**89
assert 4 * prod(S) * H**82 < 11**512
rows = tests = 0
hits = []
for s in S:
    for j in range(13 if s == 19 else 9, 89):
        rows += 1
        power = 1 << j
        assert pow(s, power, 8) == 1
        for p in S:
            assert (pow(s, power, p*p) + 3) % (p*p)
        # Include composite candidates as in the finite Lean check.
        step = 3 * (1 << (j + 1))
        for i in range(1, H // step + 1):
            q = step * i + 1
            tests += 1
            assert q < H
            if (pow(s, power, q) + 1) % q == 0:
                hits.append((s, j, q))

assert hits == [(41, 11, q) for q in (12289, 147457, 307201)]
for (_, _, q), f in zip(hits, (5, 4337, 7)):
    assert all(q % d for d in range(2, isqrt(q)+1))
    assert all(f % d for d in range(2, isqrt(f)+1))
    assert (q + 1) % f == 0
    assert f % 3 == 2 or f == 7 and (13 + 1) % f == 0
assert rows == 396
print("Verified the bounds 82 and 89 and the size inequality for a second large prime.")
print(rows, "base-height pairs,", rows * len(S), "square exclusions and", tests, "small candidates.")
print("Hits (s, j, q):", hits)
