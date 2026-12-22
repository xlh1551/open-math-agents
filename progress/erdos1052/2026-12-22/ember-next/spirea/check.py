"""Check the cubic truncation and a complete finite Ivy test."""
def ivy(x):
    while x:
        if x % 2 == 0:
            x //= 2
        elif x % 16 == 15:
            x //= 16
        else:
            return False
    return True

blocks = 0
for z in range(2**18):
    if ivy(z):
        for n in range(19):
            r = z % (1 << n)
            if 2*r < (1 << n):
                assert r % 3 == 0
                blocks += 1

trials = 0
for w in range(4, 24):
    X = 1 << w
    for t in range(1, w-2, 2):
        C = 1 << t
        for a in range(5000):
            if 2*(a*a+C) >= X:
                break
            q = 1 + a*X
            d = pow(q, -1, X**3) * (1+C*X**2) % (X**3)
            assert (d*q-1-C*X**2*d*d) % (X**3) == 0
            r = d-1
            assert r == X*((a*a+C)*X-a)
            assert 2*r < X**3
            assert r % 3 and not ivy(r)
            trials += 1
print(blocks, "separated blocks and", trials, "cubic residues")
