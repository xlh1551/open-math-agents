"""Reconstruct the two intervals, then read and verify the actual Lean lists."""
from math import gcd
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Enable assertions.")

X = 3**374

def check_order(n, a):
    # For any prime q dividing n, the order of a modulo q divides n-1
    # but not (n-1)/3. Hence X divides q-1 and q exceeds sqrt(n).
    assert (n-1) % X == 0 and 1 < n < X*X
    assert pow(a, n-1, n) == 1 and gcd(pow(a, (n-1)//3, n)-1, n) == 1

def interval(name, p, r, bases, k, radius, saving, expected):
    check_order(p, bases[0])
    check_order(r, bases[1])
    assert p % 6 == r % 6 == 1
    center = p*r
    bottom, top = center-radius, center+radius
    source = Path('Adonis'+name+'.lean').read_text()
    start = int(re.search(r'H : ℕ := (\d+)', source)[1])
    entries = re.search(r'List : List ℕ :=\s*\[([0-9,\s]+)\]', source)[1]
    proof = [int(v) for v in entries.split(',')]
    assert start == 1 + 4*((top-3)//16)
    assert start % 4 == 1 and top+1 < 4*start+16
    assert 13*saving+160 <= bottom and 4*start+saving <= bottom+16*len(proof)
    assert 2**k <= bottom <= top < 2**(k+1) and k <= saving
    heights = set()
    for i, factor in enumerate(proof):
        h = start-4*i
        assert h > 2 and h % 4 == 1
        if factor:
            assert 1 < factor < h and h % factor == 0
        else:
            assert h-1 < 2**k and pow(2, h-1, h) != 1
        heights.add(h)
    # Independently enumerate the candidates from the target and Fern bound.
    needed = set()
    for e in range(bottom, top+1):
        for h in range((e-saving)//4+1, (e+1)//4+1):
            assert 13*h >= 3*e+40
            if h % 4 == 1:
                needed.add(h)
    assert needed == heights
    zero = proof.count(0)
    assert (len(heights)-zero, zero) == expected
    print(name, 'interval size', top-bottom+1, 'residue 1 mod 6',
          sum(e%6 == 1 for e in range(bottom, top+1)))
    print('log', k, 'saving', saving, 'heights', len(needed),
          'proper divisors', len(heights)-zero, 'Fermat failures', zero)

p = 1 + 12*2517907*X
interval('First', p, 3*p-2, (3, 3), 1236, 256, 1248, (100, 10))
p = 1 + 24*6507*X
interval('Second', p, 7*((p-1)//2)+1, (2, 7), 1221, 512, 2560, (199, 25))
