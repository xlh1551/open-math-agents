"""Independent arithmetic checks for Wahlenbergia. No Data or forest is assumed here."""
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def log2(x):
    assert x > 0
    return x.bit_length() - 1


def check_lifts():
    count = 0
    for R in range(1, 13):
        M = 1 << R
        for D in range(1, 32, 2):
            buckets = [0]*M
            for y in range(M):
                k = (2*D*y) % M
                bit = 1 << (2*y//M)
                assert not (buckets[k] & bit)
                buckets[k] |= bit
                count += 1
            assert buckets == [3, 0]*(M//2)
    print("Two-lift tests", count)


def checks():
    periods = phases = equations = rows = clipped = equal = nontrivial = 0
    directions = set()
    denominators = set()
    for p in range(17, 751, 8):
        if not prime(p):
            continue
        for D in (1, 3, 5, 7, 9, 11):
            L, rem = divmod(p - 1, 2*D)
            if D == 1:
                assert not rem and L % 2 == 0 and pow(2, L, p) == 1
            if rem or L % 2 or pow(2, L, p) != 1:
                continue
            periods += 1
            for m in (1, 2, 3, 5, 7, 13, 19):
                for t in (1, 3, 5, 7, 9, 13, 19):
                    b = max(1, log2(max(m, D, t)))
                    assert D//2 < 1 << b and t//2 < 1 << b and m < 2 << b
                    assert 2*(D//2)+1 == D and 2*(t//2)+1 == t
                    for neg in (False, True):
                        if not neg and t < 7:
                            continue
                        r = m*L + (-t if neg else t)
                        e = p*r
                        if r < 1 or e % 6 != 1 or e % 5 == 0:
                            continue
                        assert log2(e) <= 2*log2(p)+b+2
                        N = (L//2)*(2*D*r + m)
                        assert 2*N == (e+t if neg else e-t)
                        sign = 1 if pow(2, N, p) == 1 else -1
                        assert pow(2, N, p) == sign % p
                        phases += 1
                        T = 1 << t
                        for u in (1, 3, 5, 7, 11, 17, 25):
                            U = 1 << u
                            F = 1 << (t//2+(u+3)//2)
                            for upper in (False, True):
                                C = U if upper else 1
                                A = T*(1+U)+C if neg else 1+U+T*C
                                H = T if neg else 1
                                K = max(0, (t+u if neg or upper else max(t,u))-log2(p))
                                P = p << K
                                assert F <= A and A+F < 8*P
                                q0 = (A-sign*F)*pow(H,-1,p) % p
                                assert (pow(2,e//2,p)*(1 << ((u+3)//2))+q0
                                        -1-U-pow(2,e,p)*C) % p == 0
                                equations += 1
                                for q in (q0, q0+p, q0+2*p, q0+3*p):
                                    if q%2 == 0 or H*q >= 8*P:
                                        continue
                                    diff = H*q + sign*F - A
                                    if neg and (not upper or q > 4*U):
                                        assert diff
                                    if not diff:
                                        equal += 1
                                        continue
                                    c, rem = divmod(abs(diff),p)
                                    assert not rem and 0 < c < 1 << (K+3)
                                    R = 1 + rows % 11
                                    M = 1 << R
                                    d = 1
                                    for j in range(1, R):
                                        val = d*d+U if upper else U*d*d+1
                                        if (val-d*q) & (1 << j):
                                            d += 1 << j
                                    v = min(u, 2*R)
                                    V = 1 << v
                                    f = 1 << (t//2+(v+3)//2)
                                    assert (V-U)%M == (f-F)%M == 0
                                    cv = V if upper else 1
                                    av = T*(1+V)+cv if neg else 1+V+T*cv
                                    val = d*d+V if upper else V*d*d+1
                                    x = H*val + (f*d if sign > 0 else 0)
                                    y = d*(av + (f if sign < 0 else 0))
                                    if diff > 0:
                                        x,y = y,x
                                    z = p % M
                                    assert z and (x+d*z*c-y)%M == 0
                                    y0 = e % M
                                    rhs = z*(m*(z-1)+2*D*(M-t%M if neg else t))
                                    assert (2*D*y0-rhs)%M == 0
                                    assert (2*D*((y0+M//2)%M)-rhs)%M == 0
                                    directions.add((neg, upper, sign, diff > 0))
                                    denominators.add(D)
                                    clipped += v < u
                                    nontrivial += m % (2*D) != 0
                                    rows += 1
    assert len(directions) == 16 and len(denominators) > 1
    print("Periods", periods, "phases", phases, "Euler equations", equations)
    print("Nonzero reconstructions", rows, "clipped", clipped, "directions", len(directions),
          "fractional slopes", nontrivial, "equalities without forest", equal)


def certificate(n,F,ell,a):
    # ell is 3 or the certified prime z from the same example.
    f = F
    while f > 1 and f % ell == 0:
        f //= ell
    assert f == 1
    assert F*F > n and (n-1) % F == 0
    assert pow(a,n-1,n) == 1 and gcd(pow(a,(n-1)//ell,n)-1,n) == 1


def lucas(z,X):
    def mul(A,B):
        a,b,c,d = A
        x,y,w,v = B
        return ((a*x+b*w)%z,(a*y+b*v)%z,(c*x+d*w)%z,(c*y+d*v)%z)
    M = (8,-1,1,0)
    Y = I = (1,0,0,1)
    assert M[0]*M[3]-M[1]*M[2] == 1 and z%3 != 0
    assert (z+1)%X == 0 and (X-1)**2 > z
    k = (z+1)//3
    while k:
        if k&1:
            Y = mul(Y,M)
        M = mul(M,M)
        k //= 2
    assert mul(Y,mul(Y,Y)) == I
    assert gcd((Y[0]-1)*(Y[3]-1)-Y[1]*Y[2],z) == 1


def examples():
    X = 3**374
    for D,m,neg,A,u in ((1,5,False,2447148,205), (1,7,True,3454588,195),
                         (3,19,False,2444266,189)):
        L = 12*A*X
        p = 1+2*D*L
        z = 2*m*A*X+(-1 if neg else 1)
        r = 1+6*z
        e = p*r
        certificate(p,X,3,2 if neg else 3)
        if neg:
            lucas(z,X)
        else:
            certificate(z,X,3,2)
        certificate(r,z,z,2)
        assert p%8 == 1 and pow(2,L,p) == 1
        t = 5 if neg else 7
        assert r == m*L+(-t if neg else t)
        a,s = log2(p),log2(e)
        W = u+(2*t if neg else 0)
        b = max(1, log2(max(m,D,t)))
        K = 101-3*b
        assert W+7*b <= 219 and s+W <= 2*a+2*K+19 and u+t <= a+K
        assert e%6 == 1 and e%5 and (e+u if neg else e-u)%4 == 2
        assert s > 1177 and r > 2*p and p > 2**590 and r%p > 768
        for h,g in ((p,r),(r,p)):
            gap = g%(h-1)
            assert min(gap,h-1-gap) >= 2**51
        print("Prime pair", m, "over", 2*D, "offset", -t if neg else t,
              "bits", a+1,log2(r)+1, "s",s, "u",u)


def budgets():
    old = 2**30+2**22+2**13+2**20+2**22+2**20+2**26+3*2**28+1
    assert 3*(2**31-old)-2*2**28 == 35627005
    count = 0
    for R in range(4,10001):
        for B,f in ((2*R//5,(7*R+8)//9),(3*R//5,(44*R+44)//45)):
            if R <= 31+f:
                continue
            layers = (B-1)//3
            assert 3*layers <= B+1
            size = 2*layers*(2*R+1)*8*776057*(1 << ((5*R+17)//18+B+3))
            assert 3*size <= 2*(1 << (28+f))
            assert (old << f)+size <= 1 << (31+f)
            for b in (1, layers):
                K = B-3*b-1
                assert K >= 0 and (b+1)+2*b+K+2+1 == B+3
            count += 1
    print("Two-window budgets",count)


def window():
    # For each coefficient size, test the smallest allowed log p when s>1177.
    count = 0
    for b in range(1, 32):
        a = (1176-b+1)//2
        K = 101-3*b
        assert 3*b+1+K == 102
        for negative in (False,True):
            max_t = min((1 << (b+1))-1, (1378-7*b)//2)
            for t in range(1 if negative else 7, max_t+1):
                W = 219-7*b
                u = W-2*t if negative else W
                if u < 0:
                    continue
                assert u <= 256 and 2*a+b+2+W <= 2*a+2*K+19
                if negative:
                    assert u+t <= a+K
                else:
                    assert max(u,t) <= a+K
                    assert (1378-7*b)//2 <= a+K
                count += 1
    for D,m,t,b,neg,u in ((1,5,7,2,False,205), (1,7,5,2,True,195),
                          (3,19,7,4,False,191)):
        assert max(D,m,t) < 1 << (b+1)
        assert u+7*b+(2*t if neg else 0) == 219
        assert 2*(t+u)+7*b <= 1378
    print("256-bit window endpoints", count)


if __name__ == "__main__":
    check_lifts()
    checks()
    examples()
    budgets()
    window()
