"""Integer tests of the prime witness inequalities without assuming actual failures."""
from itertools import product
from math import isqrt

bounds = 0
for u, g, sign in product(range(39, 204, 2), range(3, 39, 2), (-1, 1)):
    if sign < 0 and g != 3 and g < 9:
        continue
    m = (u+g)//2
    V = 1 << ((u+3)//2)
    qmin, qmax = (1 << (m-2))+1, (1 << m)-1
    if g == 3:
        qmax = min(qmax, isqrt(25 * 2**(u-2)))
        assert 9*qmax <= 8*V
    for q in (qmin, (qmin+qmax)//2, qmax):
        E = q+sign*V-3
        assert 2**m <= 9*abs(E) and abs(E) < 2**(m+1)
        bounds += 1
print(bounds, "defect tests")

counts = [0, 0]
for a, A, C, drop in product(range(6, 42), range(1, 65, 2), range(1, 16, 2), range(5)):
    u = a+1-drop
    if u % 2 == 0:
        continue
    e = (C*2**a//A) | 1
    c = A*e-C*2**a
    L = (max(A, C, abs(c))-1).bit_length()
    if not (L < a and e.bit_length()+2 <= u):
        continue
    k = ((2**u//e+2)//4)*4-2
    if k <= 0 or 16*e*k > 17*2**u:
        continue
    E = 2**u-e*k
    delta = A*2**u-C*k*2**a
    assert A*E+c*k == delta and delta % 2**u == 0
    assert a <= L+u-2 and k < 2**(L+3)
    if delta == 0:
        assert u == a+1 and C*k == 2*A and C*E == -2*c
    else:
        assert abs(delta) >= 2**u
    m = max((u+3)//2, abs(E).bit_length()-1)
    g = 2*m-u
    if 9*abs(E) < 2**m:
        continue
    assert u <= 2*L+g+2 and a <= 3*L+g and 2*a+2 <= u+g+4*L
    counts[delta == 0] += 1
assert min(counts) > 0
print(counts, "nonzero and zero differences")
