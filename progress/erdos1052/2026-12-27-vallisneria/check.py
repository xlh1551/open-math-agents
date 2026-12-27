"""Independent arithmetic checks for Vallisneria. No forest, Data, or exceptional pair is supplied."""
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def log2(n):
    return n.bit_length() - 1


def check_grade():
    total = upgraded = 0
    for a in range(1, 72):
        for k in range(24):
            for b in range(12):
                s = 2*a+b+2
                # Largest odd grade at a failure, then the first grade above the argument.
                for w in range(1, 2*a+2*k+21, 2):
                    g = s-12 if s % 2 else s-13
                    if g >= 3 and w+s <= 2*a+2*k+19:
                        assert (w+g)//2 <= a+k+3
                        assert w+b <= 2*k+17
                        upgraded += int(w+b > 2*k+7)
                    if w+g > 2*a+2*k+7:
                        assert w+g >= 2*a+2*k+8
                    total += 1
    print("Grade comparisons", total, "beyond the former sufficient width", upgraded)


def test_equations():
    n = passed = clips = equal = 0
    directions = set()
    for p in range(7, 118):
        if not prime(p):
            continue
        for m in (1, 2, 3, 4, 5, 12, 19):
            for t in range(1, 20, 2):
                for neg in (False, True):
                    if not neg and t < 7:
                        continue
                    r = m*(p-1) + (-t if neg else t)
                    e = p*r
                    if r <= 1 or e % 6 != 1 or e % 5 == 0:
                        continue
                    j = (p//2)*(r+m)
                    assert 2*j == (e+t if neg else e-t)
                    sign = 1 if pow(2, j, p) == 1 else -1
                    assert pow(2, j, p) == sign % p
                    T = 1 << t
                    for u in range(1, 30, 2):
                        D = 1 << u
                        F = 1 << ((t+u)//2+1)
                        for upper in (0, 1):
                            C = D if upper else 1
                            H = T if neg else 1
                            A = T*(1+D)+C if neg else 1+D+T*C
                            assert F <= A
                            if neg:
                                assert F <= T*D and A+F <= 4*T*D
                            else:
                                assert F*F == 4*D*T
                            a = log2(p)
                            k = max(0, (u+t if neg or upper else max(u, t))-a)
                            P = p << k
                            assert A+F < 8*P
                            candidate = ((A-sign*F)*pow(H, -1, p)) % p
                            n += 1
                            for q in (candidate, candidate+p, candidate+8*p):
                                assert (pow(2, e//2, p)*2**((u+3)//2)+q-1-D-pow(2,e,p)*C) % p == 0
                                if q % 2 == 0 or H*q >= 8*P:
                                    continue
                                z = H*q+sign*F-A
                                if neg and (not upper or q > 4*D):
                                    assert z
                                if not z:
                                    equal += 1
                                    continue
                                c, rem = divmod(abs(z), p)
                                assert not rem and 0 < c < 1 << (k+3)
                                R = 1 + passed % 11
                                M = 1 << R
                                d = 1
                                for bit in range(1,R):
                                    L = d*d+D if upper else D*d*d+1
                                    if (L-d*q) & (1 << bit):
                                        d += 1 << bit
                                v = min(u,2*R)
                                V = 1 << v
                                f = 1 << ((t+v)//2+1)
                                assert (F-f)%M == (D-V)%M == 0
                                av = T*(1+V)+(V if upper else 1) if neg else 1+V+T*(V if upper else 1)
                                L = d*d+V if upper else V*d*d+1
                                x = H*L+(f*d if sign > 0 else 0)
                                y = (av+(f if sign < 0 else 0))*d
                                if z > 0:
                                    x,y = y,x
                                assert (x+d*((p%M)*c)-y)%M == 0
                                z0 = p%M
                                assert z0
                                recovered = z0*(m*(z0-1)+(M-t%M if neg else t))
                                assert (recovered-e)%M == 0
                                directions.add((neg,upper,sign,z>0))
                                clips += v != u
                                passed += 1
    assert len(directions) == 16
    print("Euler equations", n, "nonzero reconstruction checks", passed,
          "clipped", clips, "directions", len(directions), "equalities without forest", equal)


def certificate(n,F,ell,a):
    # F is a power of the already known prime ell. Every prime factor v of n
    # has ord_v(a) divisible by F, so v>sqrt(n).
    power = F
    while power > 1 and power % ell == 0:
        power //= ell
    assert power == 1
    assert F*F > n and (n-1)%F == 0
    assert pow(a,n-1,n) == 1 and gcd(pow(a,(n-1)//ell,n)-1,n) == 1


def matrix_test(z,X):
    # A Lucas certificate for z+1 divisible by X=3^374. See README.md for the proof.
    def mul(M,N):
        a,b,c,d=M
        x,y,w,v=N
        return ((a*x+b*w)%z,(a*y+b*v)%z,(c*x+d*w)%z,(c*y+d*v)%z)
    M=(12,-1,1,0)
    Y=I=(1,0,0,1)
    assert (M[0]*M[3]-M[1]*M[2])%z == 1 and z%3 != 0
    assert (z+1)%X == 0 and (X-1)**2 > z
    k=(z+1)//3
    while k:
        if k&1:
            Y=mul(Y,M)
        M=mul(M,M)
        k//=2
    assert mul(Y,mul(Y,Y))==I
    assert gcd((Y[0]-1)*(Y[3]-1)-Y[1]*Y[2],z)==1


def examples():
    X=3**374
    for neg in (False,True):
        A=756172 if neg else 1625461
        p=1+12*A*X
        certificate(p,X,3,2 if neg else 5)
        if neg:
            z=6*A*X-1
            matrix_test(z,X)
            m,t,u,b=3,5,199,2
        else:
            z=1+38*A*X
            certificate(z,X,3,3)
            m,t,u,b=19,7,197,4
        r=1+6*z
        certificate(r,z,z,2)
        assert r==m*(p-1)+(-t if neg else t)
        e=p*r
        a,s=log2(p),log2(e)
        K=101-2*b
        w=u+(2*t if neg else 0)
        assert w+5*b<=219 and w+s<=2*a+2*K+19 and u+t<=a+K
        assert s>1177 and r>2*p and p>2**590 and e%6==1 and e%5
        assert r%p>768 and r%(p-1)==(p-1-t if neg else t)
        if neg:
            assert p-1-t>=2**51
        else:
            assert r*(1<<u) > 256*p*(1<<(2*K))
        assert (e+u if neg else e-u)%4==2
        print("Negative" if neg else "Positive", "shift prime pair, bit lengths", a+1,
              log2(r)+1, "s", s, "width", u, "K", K)


def budgets():
    old=2**30+2**22+2**13+2**20+2**22+2**20+2**26+3*2**28+1
    assert old<=2**31
    count=0
    for R in range(4,10001):
        for B,f in ((2*R//5,(7*R+8)//9),(3*R//5,(44*R+44)//45)):
            if R<=31+f:
                continue
            layers=(B+1)//2
            assert 2*layers<=B+1
            size=2*layers*(2*R+1)*8*776057*(1<<((5*R+17)//18+B+3))
            assert size<=1<<(28+f)
            count+=1
    print("Two-window budgets",count)


def window():
    # Check the worst admissible log p at s>1177 and each endpoint of the
    # 256-bit width and offset intervals. All three bounds are monotone.
    count = 0
    for b in range(44):
        K = 101-2*b
        a = (1176-b+1)//2
        cap = min((1 << (b+1))-1, (1378-5*b)//2)
        for negative in (False, True):
            for t in range(1 if negative else 7, cap+1):
                w = 219-5*b
                u = w-2*t if negative else w
                if u < 0:
                    continue
                assert 2*b+1+K == 102
                assert 2*a+b+2+w <= 2*a+2*K+19
                if negative:
                    assert u+t <= a+K
                else:
                    assert max(u,t) <= a+K
                    assert (1378-5*b)//2 <= a+K
                count += 1
    for m,t,b,negative in ((19,7,4,False),(3,5,2,True)):
        assert max(m,t) < 1 << (b+1)
        assert 199+5*b+(2*t if negative else 0) == 219
        assert 2*(t+199)+5*b <= 1378
    print("256-bit window endpoints",count)


if __name__=="__main__":
    check_grade()
    test_equations()
    examples()
    budgets()
    window()
