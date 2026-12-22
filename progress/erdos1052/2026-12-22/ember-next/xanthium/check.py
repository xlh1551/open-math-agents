"""Independent checks of the scaled coefficients, exponents and thresholds."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")

tested = 0
for b in range(5):
    for B in range(1,9):
        P = (B+1)*2**(b+1)+3
        for r in range(2,18):
            for A in sorted({1,2,2**(r-1),2**r-1,2**r}):
                for k in range(2,2**(b+1)+1,4):
                    for c in range(1,B+1,2):
                        Q = c*k+3
                        beta = 2**(r+3)*(2**r-A*k)
                        R = r+(P+3)
                        assert Q%2 and 1<Q<=P and k<=P
                        assert r+3<=R and abs(beta*Q)<=2**(2*R) and 2*r+3<=2*R
                        w = 2+r
                        a = 2*w+r+3
                        e = A*2**a-c
                        u = a+r
                        X = 2**w
                        for sign in (-1,1):
                            q = 3+2**u-e*k+sign*2**((u+3)//2)
                            assert q == Q+sign*2**(r+3)*X+beta*X**2
                        tested += 1
print(tested,"parameter tuples and",2*tested,"signed equations")

tested = 0
for a in range(1,240):
    for r in range(2,a+1):
        for D in (0,1,2,7,19):
            w = max(a-r-3,0)//2
            if a>=r+3 and a-r-3 != 2*w:
                continue
            P = 9
            K = max(0,w-D*(r+P+3))
            R = 2*D+1
            b = min(a,r)
            s = a+r-b
            C = R*b+2*D*(P+3)+2*K+3
            assert (R+1)*a <= R*s+C
            tested += 1
print(tested,"slope checks")

tested = 0
for D in range(16):
    for C in range(16):
        H = D+1
        for delta in range(40):
            a = H*(C+1)+delta
            assert D*(a//H)+C<a
            tested += 1
        for t in range(8):
            a = 2**(2*D*t+C+4)
            assert D*((a**t).bit_length()-1)+C<a
            tested += 1
print(tested,"threshold checks")
