"""Independent check using modular inverses and a stack of admissible binary prefixes."""
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def children(a, b):
    return ((a, b*2), (a+15*b, b*16))

def check(upper):
    words = excluded = calls = maximum = bits = 0
    for u in range(1, 28, 2):
        A, C = (1, 2**u) if upper else (2**u, 1)
        W = 2**((u+25)//2)
        todo = [(1, 8)]
        while todo:
            a, b = todo.pop()
            if b < W:
                todo.extend(children(a, b))
                continue
            words += 1
            q = (A*a*a+C)*pow(a, -1, W) % W
            if q == A+C:
                excluded += 1
                continue
            more = [(a, b, 1)]
            while more:
                x, mod, depth = more.pop()
                calls += 1
                maximum = max(maximum, depth)
                bits = max(bits, mod.bit_length()-1)
                assert depth <= 54 and mod <= 2**311
                if (A*x*x+C-x*q) % mod == 0:
                    more.extend((y, z, depth+1) for y, z in children(x, mod))
    assert words == 8562
    print("upper" if upper else "lower", "prefixes", words, "q=A+C", excluded,
          "calls", calls, "max depth", maximum, "max bits", bits)

rows = []
for file in ("DillCheck", "DillRows", "DillLast"):
    rows.extend((int(u), int(w)) for u,w in re.findall(
        r": dillCheck (\d+) (\d+)=true", Path(file+".lean").read_text()))
assert rows == [(u, (u+25)//2) for u in range(1,28,2)]
for upper in (True, False):
    check(upper)
