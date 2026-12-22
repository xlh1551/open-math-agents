"""Independent sign, scale and width checks for the applications of Ulmus and Quinoa."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")

shapes = upper = neg = 0
for A in range(1,14):
    for c in range(1,22,2):
        for a in range(12,66):
            e = A*2**a-c
            s = e.bit_length()-1
            assert a-1 <= s < a+A.bit_length()
            for r in range(2,13):
                u = a+r
                if u%2 == 0 or r+3 > a:
                    continue
                w = (a-r-3)//2
                X = 2**w
                assert 2*w+r+3 == a and (e-u)%2 == 0
                j = (e-u)//2
                assert e <= 3*j
                sign = -1 if e%8 in (1,7) else 1
                for k in (2,6,14,30,62):
                    q = 3+2**u-e*k+sign*2**((u+3)//2)
                    Q = c*k+3
                    alpha = sign*2**(r+3)
                    beta = 2**(r+3)*(2**r-A*k)
                    assert Q%2 == 1 and Q > 1
                    assert q == Q+alpha*X+beta*X**2
                    assert 2**u == 2**(2*r+3)*X**2
                    neg += beta < 0
                    shapes += 1
            e = A*2**a+c
            s = e.bit_length()-1
            w = (s+1)//2
            assert w <= a and e%2**w <= c
            upper += 1
print(shapes,"quadratic shapes,",neg,"negative quadratic coefficients,",upper,"positive offsets")
thresholds = 0
for B in range(1,21):
    for b in range(20):
        for K in range(1,41):
            a = 8*(B*2**(b+1)+3)+B+b+6*K+4
            assert a >= 6*K and a >= B+b+3+2*K and a >= 8*(B*2**(b+1)+3)
            assert 5*(b+B)+455 <= 18*((5*(b+B)+472)//18)
            thresholds += 1
for a in range(4,512):
    assert a*a <= 2**a
print(thresholds,"parameter bounds and 508 growth checks")
