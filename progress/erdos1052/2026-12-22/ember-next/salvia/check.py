"""Reconstruct the binary windows independently, then check cycles and carries."""
from itertools import product
from pathlib import Path
import re

source = Path(__file__).with_name("SalviaWords.lean").read_text()
mask = int(re.search(r"salviaMask : ℕ := (0x[0-9a-f]+)", source)[1], 16)
M = 4096
base = [set(range(1 << n)) for n in range(4)]
for m in range(4, 18):
    base.append({2*z for z in base[m-1]} | {16*z+15 for z in base[m-4]})
words = {x//8 % M for x in base[17]}
assert len(words) == 178
assert mask == sum(1 << x for x in words)
oxal = [x for x in range(240) if all((x >> i) % 15 in (0, 1, 3, 7) for i in range(5))]
triples = [(x, y, z) for x, y, z in product(oxal, repeat=3)
           if x % 15 == (x % 16 + y) % 15 and y % 15 == (y % 16 + z) % 15]
assert len(triples) == 181
assert words == {x%16 + 16*(y%16) + 256*(z%16) for x, y, z in triples}
missing = set(range(M)) - {(x-y-b)%M for x, y, b in product(words, words, range(2))}
assert len(missing) == 12 and 2634 in missing
print(len(words), "words from", len(triples), "triples, missing", sorted(missing))

carries = 0
for v in range(6):
    shift = 1 << v
    for x, y, eps in product(range(shift), range(shift), range(2)):
        w = (x-y-eps) % (M*shift)
        assert w//shift == (-int(x < y+eps)) % M
        carries += 1
cycles = 0
for D, b, v in product([3, 11, 513, 8193, 12345679], [1, 5, 4095, 8411], [0, 2, 10, 17]):
    m = M << v
    inv = pow(D, -1, m)
    residues = {(-(17+k*(b << v))*inv % m) >> v for k in range(M)}
    assert len(residues) == M
    assert 2634 in residues
    cycles += 1
print(carries, "carry checks and", cycles, "complete progressions")
assert 2*8192*4095 == 67092480
assert 67092480+1+3 <= 2**26 and 226*8192 < 2**26
