"""Test the rational identity and all exponent comparisons with integer arithmetic."""
from itertools import product

def log2(n):
    return max(0, n.bit_length()-1)

def check_costs(a, u, g, L):
    m, r = (u+g)//2, u-a
    assert 2*m == u+g and r >= 2
    B, w = max(2*L+r, L+m), min(a, r)
    if a > B+1:
        return False
    t, x = u-2*w, u+g+4*L+2-2*a
    assert 2*L <= x and L+B+3-a <= x+2 and t <= x+g+2 and a <= w+t
    s = w//(g+t+1)
    assert a <= (s+2)*(2*g+3)*(x+1)
    assert 18*log2(x+1) <= x+59
    if 18*log2(s) <= 840+5*(x+3):
        assert 2*a+3*log2(a) <= u+g+4*L+3*log2(2*g+3)+163
    return True

rows = 0
for a, L, g in product(range(2, 81), range(12), range(3, 21, 2)):
    for u in range(a+2+(1-a%2), 3*a+5, 2):
        rows += check_costs(a, u, g, L)
print(rows, "cost estimates")
signs = [0, 0]
for a, A, C, u_off, g in product(range(5, 52), range(1, 16, 2), range(1, 16, 2),
                                [-3, -1, 1, 3], [3, 7, 9]):
    u, L = 2*a+u_off, 4
    m, r, w = (u+g)//2, u-a, min(a, u-a)
    B = max(2*L+r, L+m)
    x = u+g+4*L+2-2*a
    e = ((C << a) // A) | 1
    c = A*e-(C << a)
    assert abs(c) <= 2**L and C*2**(a-1) <= A*e
    for X in (-2**((u+3)//2), 2**((u+3)//2)):
        k = ((3+2**u-X)//e-2)//4*4+2
        q = 3+2**u-X-e*k
        if not (0 < q < 2**m and k > 0):
            continue
        delta = (A << r)-C*k
        assert delta%4 == 2 and e*delta == (c << r)+C*(q+X-3)
        assert 2**(a-1)*abs(delta) < 4*2**B
        assert a <= B+1 and abs(delta) < 2**(B+3-a)
        residue = 3*A*C+c*delta
        assert (A*C*q-residue) % 2**w == 0
        assert max(abs(residue), A*C) <= 2**(x+3)
        signs[X > 0] += 1
assert min(signs)
print(signs, "identity checks for negative and positive shifts")
