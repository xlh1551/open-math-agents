"""Independent arithmetic for the shifted block and the endpoint."""
def ivy(y):
    return all(len(run) % 4 == 0 for run in bin(y)[2:].split("0"))

shifts = blocked = parity = widths = 0
for l in range(3, 24):
    x = 1 << l
    for z in range(15, 200, 30):
        A = 1 + x*z
        Q = (A-2)*(A-1)+1
        assert A*Q == 1 + (x*z)**3
        for u in (4*l+1, 4*l+3):
            for t in range(1, 513, 2):
                if (x**3*t-2**u) % 15:
                    continue
                q = Q+x**3*t
                assert q % 3 == 0
                B = (-pow(q, -1, 2*x)*(t+z**3+x*z*t)) % (2*x)
                d = A + x**3*B
                assert B % 2 == 0 and (d*q-1) % (2*x**4) == 0
                assert (B+t+z**3) % (2*x) == x
                shifts += 1
                if t+z**3 < x:
                    assert B == x-t-z**3 and B % 3 != 0
                    assert not ivy(B)
                    blocked += 1
                if l % 2 == 0:
                    assert t % 15 in (2,8) and t >= 17
                    parity += 1
for u in range(3, 280, 2):
    for g in range(3, u+1, 2):
        m = (u+g)//2
        if m % 2:
            continue
        for l in range(3, min((u-g)//4-4, (m-1)//3)+1):
            r = 1 - l%2
            n = (u+l+r)//2
            b, c = n-3*l, m-3*l
            for p in range(l+4, (u-g)//4+1):
                a = p-l
                assert 2*a+c+r <= 2*b and u+r == 5*l+2*b
                if 2*p < 3*l:
                    if r == 1 and c < 6:
                        continue
                    if (2**a-1)**3 + 2**c-1 < 2**l:
                        continue
                    assert l <= 3*b-4-9*r
                assert 17*n+3 <= 10*u
                widths += 1
assert shifts and blocked and parity and widths
print(shifts, "shifts,", blocked, "excluded blocks,", parity, "parity checks,", widths, "endpoints")
