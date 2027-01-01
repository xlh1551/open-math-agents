"""Recount the admissible degrees from the height bound by integer division."""
from math import isqrt
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions")

floors = {11: 12, 17: 9, 19: 13, 53: 18, 79: 12}
height = 511705088 * 1024
cutoff = 2**18
by_degree = Counter()
by_base = Counter()
residues = Counter()
for base, floor in floors.items():
    weight = (base**1024).bit_length() - 1
    assert weight == {11: 3542, 17: 4185, 19: 4349, 53: 5865, 79: 6455}[base]
    for level in range(floor, 28):
        cap = height // (weight << level)
        assert cap < cutoff
        assert isqrt(cap) < 512
        for prime in range(3, isqrt(cap) + 1, 2):
            if any(prime % i == 0 for i in range(3, isqrt(prime) + 1, 2)):
                continue
            for p in floors:
                modulus = p**7
                v = pow(base, (1 << level) * prime, modulus)
                for degree in range(2, 6):
                    if prime**degree > cap:
                        break
                    nxt = pow(v, prime, modulus)
                    assert (nxt + v + 2) % modulus, (base, level, prime, p, degree)
                    v = nxt
                    residues[degree] += 1
                    if p == 11:
                        by_degree[degree] += 1
                        by_base[base] += 1
assert by_degree == {2: 775, 3: 213, 4: 100, 5: 57}
assert all(residues[j] == 5 * count for j, count in by_degree.items())
assert sum(residues.values()) == 5725
print("Admissible triples by degree", dict(sorted(by_degree.items())))
print("Admissible triples by base", dict(sorted(by_base.items())))
print("Residue tests by degree", dict(sorted(residues.items())))
print("Total residue tests", sum(residues.values()))
