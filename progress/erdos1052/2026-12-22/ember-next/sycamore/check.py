"""Check separation and the positive cubic congruence by direct inversion."""
def ivy(z):
    while z:
        if z%2 == 0:
            z //= 2
        elif z%16 == 15:
            z //= 16
        else:
            return False
    return True

def test(u, w, g, q):
    m = (u+g)//2
    assert q < 2**m
    M = 1 << (w+u)
    Y = 1 << u
    # Solve qd = 1 + Yd² modulo M. Since w <= u, two inversions suffice.
    inv = pow(q, -1, M)
    d = (1+Y*inv**2)*inv % M
    assert (d*q-1-Y*d*d)%M == 0
    A = d % (1 << w)
    p = (A-1).bit_length()
    T = A*q-1
    assert T%(1 << w) == 0
    R = A*(1-T+T*T+A*A*Y)
    assert 0 < R <= 2**(3*p+u+g+1) and R%M == d
    if A%15 == 1:
        assert R%3 != 1
    if w > 3*p+g+2:
        assert 2*(A-1) < 1 << w
        assert 2*(R-1) < M
        assert not ivy(d-1)
        return True
    return False

cases = 0
small = 0
for u in range(3, 24, 2):
    for w in range(u//2+1,u+1):
        for g in [3,5,7,9]:
            for q in range(1, min(4096,1 << ((u+g)//2)), 8):
                small += test(u,w,g,q)
                cases += 1
targeted = 0
for A in [9,17,33,121,241,481,1921]:
    p = (A-1).bit_length()
    for w in range(3*p+6, 151):
        q = pow(A, -1, 1 << w)
        assert q > 1 and q%8 == 1
        assert test(2*w-1,w,3,q)
        targeted += 1
print(targeted, "additional tests with prescribed A > 1")
assert small > 0
print(cases, "cubic congruences,", small, "short positive representatives excluded")
