"""Independent arithmetic checks for the signed expansion and coefficient choice."""
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def coefficients(a,b,c,q,n):
    f = [1,-a]
    while len(f) <= n:
        t = len(f)-2
        conv = sum(f[i]*f[t-i] for i in range(t+1))
        f.append(-a*f[-1]-b*q*f[-2]+c*conv)
    return f


tests = intervals = good = negative = 0
for (q,p),a,b,c in product([(3,3),(5,5),(9,3),(15,3),(15,5),(25,5),(31,31)],
                            [-16,-3,0,1,16], [-7,0,1,31], [1,16,128]):
    f = coefficients(a,b,c,q,96)
    for m in range(49):
        assert any(f[i]%p for i in range(m,2*m+1))
        intervals += 1
    for w,n in product([1,2,5,17,36],[0,1,2,3,5,7,12,18]):
        X = 2**w
        Z = X**n
        mod = X*Z
        R = q**(n+1)
        # Iterate the original equation modulo X^(n+1).
        inv = pow(q+a*X+b*X**2, -1, mod)
        d = 0
        for _ in range(n+1):
            d = (1+c*X**2*d*d)*inv%mod
        assert ((q+a*X+b*X**2)*d-1-c*X**2*d*d)%mod == 0
        H = sum(f[i]*q**(n-i)*X**i for i in range(n+1))
        U = sum(abs(f[i])*q**(n-i) for i in range(n+1))
        assert abs(H) <= Z*U and (R*d-H)%mod == 0
        Y, r = divmod(d-1,Z)
        beta, rem = divmod(H-R*(r+1),Z)
        assert rem == 0 and abs(beta) <= U+R and (R*Y-beta)%X == 0
        assert (beta-f[n])%p == 0
        tests += 1
        good += beta%p != 0
        negative += beta < 0
print(intervals, "coefficient intervals,", tests, "expansions,", good, "units,", negative, "negative carries")
