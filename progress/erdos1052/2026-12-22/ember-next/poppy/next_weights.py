"""Exploratory 17017-state bound for a possible successor to Poppy.

This does not participate in any Lean proof. The --packed option prints
the proposed weight numeral with nine bits per entry, low index first.
"""
from math import gcd
import sys

modulus = 7 * 11 * 13 * 17
f = pow(2, -1, modulus)
g = pow(16, -1, modulus)
assert (modulus, f, g) == (17017, 8509, 7445)
a, b, den = 33 * 40**3, 33**4, 40**4
rows = [(i, (f*i + 1) % modulus, g*i % modulus)
        for i in range(modulus) if gcd(i, modulus) == 1]
w = [5] * modulus
for iteration in range(5000):
    v = [0] * modulus
    for i, j, k in rows:
        v[i] = max(5, (a*w[j] + b*w[k] + den-1) // den)
    if v == w:
        break
    w = v
else:
    raise ValueError("no fixed point found")
assert all(w[i] >= 5 and a*w[j] + b*w[k] <= den*w[i] for i,j,k in rows)
assert all(not w[i] for i in range(modulus) if gcd(i,modulus) > 1)
assert max(w) < 512
assert 5*sum(w)*40**4 <= 2**23 * 33**4
assert 8*33 + 40 <= 8*40
assert 40**18 <= 2**5 * 33**18
packed = sum(value << (9*i) for i,value in enumerate(w))
assert all((packed >> (9*i)) % 512 == value for i,value in enumerate(w))
if "--packed" in sys.argv:
    print(hex(packed))
else:
    print("Index of fixed point, unit rows, max, sum, packed bits")
    print(iteration,len(rows),max(w),sum(w),packed.bit_length())
    print("Arithmetic checks passed. The extension has no Lean certificate here.")
