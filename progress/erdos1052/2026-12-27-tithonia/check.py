"""Independent integer checks of the recurrence, exceptional cases and count."""


def test_reduction():
    count = zeros = 0
    for J in range(1, 9):
        for H in (2, 4, 8, 16):
            W = J * H
            for L in range(-40, 41):
                A, B = 0, 1
                w, next_w = 2, W
                for m in range(1, 25):
                    A, B = W*A + B, J*L*A
                    w, next_w = next_w, W*next_w + J*L*w
                    assert w == W*A + 2*B
                    assert (-J*L)**m == B*B + W*A*B - J*L*A*A
                    for b in (1, m//2, m, 2*m, 3*m):
                        for s in (2**b, -2**b):
                            count += 1
                            c, x = J**m - s*B, s*A
                            form = J**m - s*w + s*s*(-L)**m
                            assert J**m*form == c*c - W*c*x - J*L*x*x
                            if form:
                                continue
                            zeros += 1
                            assert x and c and (m % 2 or s > 0)
                            assert c**m*x == A*c*x**m + B*x**(m+1)
                            assert s*c**m == (J*x)**m
                            assert b % m == 0
                            k = b//m
                            assert J % 4**k == 0 and abs(2**k*c) == abs(J*x)
                            eps = 1 if c*x > 0 else -1
                            assert 4**k*L == J*(1-eps*2**k*H)
    assert zeros > 0
    print("Quadratic reductions", count, "including", zeros, "algebraic zeros")


def test_signs():
    # k=1 and g=m+1. Test both exclusions at the smallest permitted p=H.
    for m in range(16, 513, 16):
        g = m + 1
        H = 2**m
        B = H*H//2
        assert pow(2, g, g) != 1
        assert g*(1+B) < 2*H*(m//4)*(1+2*H)
    # For k>=2, 4**(k+1) divides m, so only these ten cases can remain.
    pairs = []
    k = 2
    while 4**(k+1) <= 512:
        for m in range(4**(k+1), 513, 4**(k+1)):
            g = (2*k-1)*m+1
            rem = pow(2, k*(m+1), g)
            assert rem not in (1, g-1)
            pairs.append((k,m))
        k += 1
    assert len(pairs) == 10
    print("Both signs excluded for k=1 and for", pairs)


def test_256():
    # For each allowed width, side and even h, slack determines the side.
    cases = 0
    for u in range(1,257,2):
        H = 2**((u+1)//2)
        for side in range(2):
            C = 2**(side*u)
            for h in range(4,513-side*u,2):
                v = 512-h-side*u
                assert v%2 == side and h == 512-v-(v%2)*u
                T = 2**(h//2)
                p = 2**370
                assert H <= 2**128 and T <= p
                assert 2*C*T*T <= 8*p*2**max(140-v,0)
                assert 1+2**u+2*H*T < 8*p*H
                assert H*H == 2**(u+1)
                # Check both sign ranges of the index and recover both endpoints.
                cap = 2**128
                extra = 2**max(140-v,0)
                assert 6*p*H-1+2*H*T < 8*p*cap
                assert 1+2**u+2*C*T*T+2*H*T < 8*p*(cap+extra)
                for a,b in [(0,0), (cap-1,0), (0,cap+extra-1)]:
                    code = a if b == 0 else cap+b
                    assert code < 2*cap+extra
                    assert (code if code < cap else 0, max(0, code-cap)) == (a,b)
                cases += 1
    print("Admissible slack records", cases)
    c = (5*((749+256-12)//2)+17)//18
    assert c == 138
    P = 5*sum(m*(4 if m%2 == 0 else 1) for m in range(3,513))
    assert P == 1643475
    assert sum(2**max(140-v,0) for v in range(513)) <= 2**141+513
    Q = 128*(2*513*2**128+2**141+513)
    tails = (320*257*513+224*257*141)*2**140
    assert 2**(31+c)+P*Q+tails <= 2**170
    print("Count below 2**170 by", 2**170-(2**(31+c)+P*Q+tails))


if __name__ == "__main__":
    test_reduction()
    test_signs()
    test_256()
