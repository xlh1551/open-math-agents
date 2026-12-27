"""Synthetic arithmetic checks for Urospermum. No Data instances or Lean checks."""
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % a for a in range(2, isqrt(p) + 1))


def pol(side, d, b):
    return d*d + b if side else b*d*d + 1


def lift(side, q, b, bits):
    d = 1
    for i in range(1, bits):
        if (pol(side, d, b) - d*q) & (1 << i):
            d += 1 << i
    assert (pol(side, d, b) - d*q) % (1 << bits) == 0
    return d


def test_rows():
    total = compatible = zero = clipped = composite = 0
    signs = set()
    for p in range(7, 340):
        if not prime(p):
            continue
        a = p.bit_length() - 1
        sigma = 1 if p % 8 in (1, 7) else -1
        assert pow(2, p//2, p) == sigma % p
        for r in range(7, 96, 2):
            e = p*r
            if e % 6 != 1 or gcd(e, 5) > 1:
                continue
            b = r.bit_length() - 1
            for u in range(1, 88, 2):
                D = 1 << u
                F = 1 << (r//2 + (u+3)//2)
                assert F*F == 4*D*(1 << r)
                for side in (0, 1):
                    C = D if side else 1
                    A = 1 + D + (1 << r)*C
                    target = A - sigma*F
                    B = max(0, u+b-a, r+side*u+b-a, (u+3*b-a-7+1)//2)
                    K = max(0, B-b)
                    P = p << K
                    assert D < 2*P and C << r < 2*P and r*D <= 256*p*(1 << (2*K))
                    assert F <= 4*P
                    assert A + F < 8*P
                    assert (target + pow(2, e//2, p)*pow(2, (u+3)//2, p)
                            - (1+D) - pow(2, e, p)*C) % p == 0
                    for q in (target % (8*p), target % (8*p) + 8*p):
                        total += 1
                        assert q % 8 == (1+D) % 8
                        if not 16*q*q < D*e:
                            continue
                        assert q < 4*P and q + F < 8*P
                        if q == target:
                            zero += 1
                            continue
                        compatible += 1
                        composite += int(not prime(r))
                        c = abs(q-target)//p
                        assert c*p == abs(q-target) and c%8 == 0 and 0 < c < 1 << (K+3)
                        assert K > 0
                        R = 3 + total % 18
                        M = 1 << R
                        d = lift(side, q, D, R)
                        v = min(u, 2*R)
                        clipped += int(v < u)
                        V = 1 << v
                        W = 1 << (r//2 + (v+3)//2)
                        X = pol(side, d, V) + (W*d if sigma == 1 else 0)
                        Y = (1+V+((V if side else 1) << r)+(W if sigma == -1 else 0))*d
                        if q > target:
                            X,Y = Y,X
                        assert (X + d*((p%M)*c) - Y) % M == 0
                        assert e%M == (p%M*r)%M
                        signs.add((side, sigma, q > target))
    assert {(side, s, False) for side in (0, 1) for s in (-1, 1)} <= signs
    assert (0, 1, True) in signs
    print('Synthetic congruences', total, 'size-compatible nonzero', compatible,
          'composite cofactors', composite, 'clipped widths', clipped,
          'synthetic equalities', zero, 'side and sign combinations', len(signs))


def test_shifted():
    checked = composite = exact = below = 0
    signs = set()
    for p in range(7, 160):
        if not prime(p):
            continue
        a = p.bit_length() - 1
        for m in (1, 2, 5, 8, 19, 24, 511, 1871, 2**33 - 1):
            for t in range(7, 36, 2):
                r = m*(p-1) + t
                e = p*r
                if e % 6 != 1 or gcd(e, 5) > 1:
                    continue
                b = max(m, t).bit_length() - 1
                assert r <= p << (b+1) and e.bit_length()-1 <= 2*a+b+2
                n = (p//2)*(r+m)
                assert e == 2*n+t
                sigma = pow(2, n, p)
                assert sigma in (1, p-1)
                sigma = 1 if sigma == 1 else -1
                # Report a lower bound without trial division up to sqrt(r) for large r.
                is_composite = (not prime(r) if r <= 2**28 else
                                any(r % q == 0 for q in (7,11,13,17,19)))
                for u in range(1, 52, 2):
                    D, F = 1 << u, 1 << (t//2 + (u+3)//2)
                    assert F*F == 4*D*(1 << t)
                    for side in (0, 1):
                        K = max(0, (u+b-6)//2, u-a, t+side*u-a)
                        B = 2*b+1+K
                        P = p << K
                        assert u+5*b <= 2*B+5 and r*D <= 256*p << (2*K)
                        assert D <= P and (1 << (t+side*u)) <= P
                        A = 1 + D + (1 << (t+side*u))
                        target = A - sigma*F
                        assert (target + pow(2, e//2, p)*pow(2, (u+3)//2, p)
                                - 1 - D - pow(2, e, p)*(D if side else 1)) % p == 0
                        assert A+F < 8*P
                        for q in (target % (8*p), target % (8*p) + 8*p):
                            if 16*q*q >= D*e:
                                continue
                            assert q+F < 8*P and q % 8 == (1+D) % 8
                            if q == target:
                                exact += 1
                                continue
                            c = abs(q-target)//p
                            assert c*p == abs(q-target) and 0 < c < 1 << (K+3)
                            assert K > 0 and c % 8 == 0
                            R = 1 + checked % 16
                            M = 1 << R
                            d = lift(side, q, D, R)
                            v = min(u, 2*R)
                            V, W = 1 << v, 1 << (t//2+(v+3)//2)
                            X = pol(side, d, V) + (W*d if sigma == 1 else 0)
                            Y = (1+V+(1 << (t+side*v))+(W if sigma == -1 else 0))*d
                            if q > target:
                                X, Y = Y, X
                            z = p % M
                            assert (X + d*z*c - Y) % M == 0
                            assert z*(m*(z-1)+t) % M == e % M
                            checked += 1
                            composite += int(is_composite)
                            below += int(t < m)
                            signs.add((side,sigma,q > target))
    assert below and composite and len(signs) >= 5
    print('Shifted nonzero checks', checked, 'certified composite cofactors', composite,
          'below mp', below, 'synthetic equalities', exact, 'side and sign combinations', len(signs))


def test_example():
    # For N with F = ell^k dividing N-1 these tests put F in the
    # multiplicative order of the witness at every prime divisor of N.
    A, X = 1625461, 3**374
    p, z = 1+12*A*X, 1+38*A*X
    r = 1+6*z
    known = {3}
    for N, ell, k, a in ((p,3,374,5), (z,3,374,3), (r,z,1,2)):
        F = ell**k
        assert ell in known and N > 1 and F*F > N and (N-1)%F == 0
        assert pow(a,N-1,N) == 1 and gcd(pow(a,(N-1)//ell,N)-1,N) == 1
        known.add(N)
    e = p*r
    s = e.bit_length()-1
    u = 189
    j = (e-u)//2
    assert (p.bit_length(),r.bit_length(),s,e%60) == (617,622,1238,31)
    assert e-2*j == u and r == 19*(p-1)+7 and j%2 == 1
    assert r > 2*p and (r-1)//p == 18 and r-18*p > 768 and s > 1177
    assert u+5*4 == 209 and 2*(7+u)+5*4 <= 1378
    print('Certified arithmetic example with r = 19p - 12, prime factor bit lengths',
          p.bit_length(),r.bit_length(),'and s =',s)


def test_window():
    pairs = 0
    for b in range(42):
        K = 101-2*b
        # Smallest a compatible with s >= 1178 and s <= 2a+b+2.
        a = (1176-b+1)//2
        assert 2*b+1+K == 102 and K > 0
        assert 2*(a-1)+b+2 < 1178 <= 2*a+b+2
        for u in range(210-5*b):
            assert u+b+1 <= 2*K+8 and u <= a+K
            tmax = min((1378-5*b)//2, 2**(b+1)-1)
            if tmax >= 7:
                upper = min((1378-5*b)//2-u, 2**(b+1)-1)
                assert tmax <= a+K and upper+u <= a+K
                pairs += 1
    for b, m, t, u in ((4,31,31,189), (8,511,500,169), (32,2**33-1,560,49)):
        assert max(m,t) < 2**(b+1) and u+5*b == 209
        assert 2*(t+u)+5*b <= 1378
    print('Admissible width and index pairs at R = 256',pairs)


def test_fibers():
    checked = 0
    for R in range(1, 11):
        M = 1 << R
        for L in range(1, R+1):
            rows = [set() for _ in range(M)]
            for p in range(1, M, 2):
                for c in range(1, 1 << L):
                    rows[(p*c) % M].add(p)
                    checked += 1
            assert max(map(len, rows)) <= 1 << (L-1)
    print('Limonium products', checked)


def test_budget():
    old = sum(1 << i for i in (30,22,13,20,22,20,26,28))
    assert old + 2*(1 << 28) + 1 <= 1 << 31
    for wide in (False, True):
        cases = 0
        for R in range(4,10001):
            B = (3 if wide else 2)*R//5
            f = (44*R+44)//45 if wide else (7*R+8)//9
            if R <= f+31:
                continue
            cases += 1
            t = R//20
            J = (5*R+17)//18
            assert R >= 144 and B+3 <= R
            assert 12*(t+1) <= 1 << t
            assert B+1 <= 1 << t and 2*R+1 <= 1 << (t+2)
            assert 64*R <= 1 << f and 64*R < 1 << R
            assert B+2*t+J <= f
            rows = (B+1)*(2*R+1)*8*776057*(1 << (J+B+3))
            assert rows <= 1 << (28+f)
            assert (old << f) + 2*rows + 64*R <= 1 << (31+f)
        print('Wide' if wide else 'Standard', 'nontrivial budgets', cases)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    test_rows()
    test_shifted()
    test_example()
    test_window()
    test_fibers()
    test_budget()
