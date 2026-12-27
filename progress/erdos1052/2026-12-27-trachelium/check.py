"""Independent arithmetic checks. The input records are synthetic."""
from itertools import product


def collapsed():
    # H=T and h=u+1. Include the endpoint 2m=2^R and odd factors in m.
    checked = 0
    for R in range(5, 12):
        M, W = 2**(2*R), 2**R
        seen = {}
        for m in {W//2, 16, 48}:
            if 2*m > W:
                continue
            for k in (1, 2):
                if m % 4**(k+1):
                    continue
                u = 2*m*k-1
                g = u+2-m
                H = 2**((u+1)//2)
                B = 2**u
                assert H == 2**((m+g-1)//2) and ((u+1)//2)//m == k
                for sign in (-1, 1):
                    z = sign*2**k
                    assert (z*H-1) % 2
                    for i in range(2*W):
                        p = i*g
                        q = 1+B+2*m*i*(z*H-1)//(z*z)
                        assert z*z*g*(q-1-B) == (z*H-1)*2*m*p
                        d = 1
                        for b in range(1, 2*R):
                            if (d*q-1-B*d*d) % (2**(b+1)):
                                d += 2**b
                        assert d % 2 and (d*q-1-B*d*d) % M == 0
                        val = p*(m*p+g) % W
                        key = (m,u,sign,(d-1) % M)
                        assert seen.setdefault(key,(p%W,val)) == (p%W,val)
                        checked += 1
    print("Reduced zero records with both signs", checked)


def rows():
    count = 0
    # The slope identity only needs the algebraic link, even off H=T.
    for k, odd in product(range(1, 5), (1, 3, 17)):
        m = 4**(k+1)*odd
        J = m//4
        for u, T, sign, eps in product(range(1,20,2), (4, 16, 32, 1024), (-1,1), (-1,1)):
            H, z, B = 2**((u+1)//2), eps*2**k, 2**u
            D = T*T - sign*H*T
            L = J*(1-z*H)//(z*z)
            assert z*z*L == J*(1-z*H)
            A = z*z*D-1+z*H
            assert A%2
            for g in (1, 3, 5, 7, 21):
                if (J*D-L)%g:
                    continue
                n = (J*D-L)//g
                for p in (11,127,509):
                    q = 1+B+2*D+8*p*n
                    assert z*z*g*(q-1-B-2*D) == 2*m*p*A
                    count += 1
    print("Synthetic cleared identities", count)


def residues():
    tests = witnesses = 0
    for R in range(1,8):
        W, M = 2**R, 2**(2*R)
        for u in (1,3,5,7):
            B = 2**u
            m = W//2
            # Test the extreme coefficient 2m=2^R with arbitrary odd unit.
            for A in (1,-3,7):
                codes = {}
                for p in range(2*W):
                    q = (1 + B + 2*m*A*p) % M
                    # Choose the unique odd d with d*q = 1+B*d*d mod M.
                    d = 1
                    for i in range(1,2*R):
                        if (d*q-1-B*d*d) % (2**(i+1)):
                            d += 2**i
                    assert (d*q-1-B*d*d) % M == 0
                    assert codes.setdefault((d-1)%M,p%W) == p%W
                    tests += 1
    for R in range(1,9):
        for c in range(1,2**R+1):
            for A in (1,-3,5):
                for n in range(2**(R+1)):
                    if (c*A*n) % (2**(2*R)) == 0:
                        assert n % (2**R) == 0
                    witnesses += 1
    print("Residue reconstructions", tests, "cancellation tests", witnesses)


def budget():
    assert 160*672**2*224 < 2**34
    assert 4*672**3*224*776057 < 2**58
    old = 2**30+2**22+2**13+2**20+2**22+2**20
    assert old+2**28+2**26 < 2**31
    for wide in (False,True):
        minimum = {}
        nontrivial = 0
        for R in range(4,10001):
            if wide:
                T,U,G,A0,K0,f = 141*R//25,7*R//5,93*R//25,141*R//50,(9*R+9)//10,(44*R+44)//45
            else:
                T,U,G,A0,K0,f = 23*R//5,R,3*R,23*R//10,(7*R+9)//10,(7*R+8)//9
            if f+31 >= R:
                continue
            nontrivial += 1
            assert R >= 144
            t = (R-144)//80
            A,K,b = A0-5-t,K0+5+t,11+2*t
            V = A+K
            L = (U+1)//2
            assert 2*R <= A and K <= A and U <= 2*K
            assert G <= V <= 4*R and 2*A+b-1 <= T
            assert V+1 <= 672*(t+1) and U+1 <= 224*(t+1)
            assert V+1 <= 2**b
            assert K >= L+20+2*t
            assert f >= K+6+3*t and f >= (10*R+17)//18+32+4*t
            Y = (V+1)*2**L
            Bnd = (V+1)*Y + 2**(K+1)+V+1
            assert Bnd <= 4*2**K
            # After recovering the gap and k, the zero record has one sign bit.
            sharp = 2*(V+1)*(U+1)*776057*2**((10*R+17)//18)
            regular = 40*(V+1)**2*(U+1)*Bnd
            singular = 4*(V+1)**3*(U+1)*776057*2**((10*R+17)//18)
            assert sharp <= singular
            assert regular <= 2**(28+f) and singular <= 2**(26+f)
            assert old*2**f + regular + singular <= 2**(31+f)
            for key,value in (("start",R), ("tail margin", f-K-3*t),
                              ("zero margin", f-(10*R+17)//18-4*t),
                              ("slack margin", K-L-2*t)):
                minimum[key] = min(value, minimum.get(key,value))
        print("Wide" if wide else "Standard",nontrivial,"nontrivial budgets",minimum)


if __name__ == "__main__":
    rows()
    collapsed()
    residues()
    budget()
