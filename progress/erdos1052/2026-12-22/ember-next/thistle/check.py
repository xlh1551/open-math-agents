"""Check the digit obstruction, inverse and width arithmetic separately."""
def ivy(n):
    return all(len(s) % 4 == 0 for s in bin(n)[2:].split("0"))

assert ivy(30) and 30 % 8 == 6
allowed = {n % 8 for n in range(1 << 12) if ivy(n)}
assert allowed == {0, 4, 6, 7}
digits = inverse = bounds = 0
for l in range(3, 22):
    survivors = set()
    for v in range(1, 26, 2):
        i = min(l, v)
        M = 8 << i
        for z in range(15, 256, 16):
            d = 1 + (z << l)
            for X in range(1, 32, 2):
                reduced = (d**3 - 1 + (X*X << v)*pow(d, -1, M)) % M
                assert reduced == (3*(z << l) + (1 << v)) % M
                if (reduced >> i) in allowed:
                    survivors.add(v)
                digits += 1
    assert survivors == {l + (1 - l%2)}
for l in range(3, 32):
    for z in range(15, 256, 30):
        A = 1 + (z << l)
        Q = (A-2)*(A-1)+1
        assert 0 < Q <= A**2 and A*Q == (A-1)**3+1
        assert Q % 3 == 1 and (A*Q-1) % (1 << (3*l)) == 0
        inverse += 1
for u in range(3, 300, 2):
    for g in range(3, u+1, 2):
        m = (u+g)//2
        for l in range(3, min((u-g)//4-4, (m-1)//3)+1):
            n = (u+l+1)//2
            assert 8*n+g+12 <= 5*u and 12*n <= 7*u+g+4 and 5*n+2 <= 3*u
            bounds += 1
assert bounds and inverse and digits
print(digits, "digit tests,", inverse, "inverse identities,", bounds, "width tests")
