"""Check the majorant and both shifts using signed quadratic coefficients."""
from itertools import product
if not __debug__:
    raise SystemExit("Run with assertions enabled")


def coeffs(a,b,c,depth):
    v = [1,-a]
    for i in range(depth-1):
        v.append(-a*v[-1]-b*v[-2]+c*sum(v[j]*v[i-j] for j in range(i+1)))
    return v


def size(f,q,n):
    return sum(q**(n-i)*abs(f[i]) for i in range(n+1)) + q**(n+1)


major = coeffs(-1,-1,1,16)
bounds = shifts = units = 0
for q,p in [(3,3),(9,3),(15,5),(31,31),(1093,1093)]:
    for r in (0,1,3,9,15):
        L = 2**r
        for a,b,c in product([-L,1,L],[-(L**2//q),0,L**2//q],[1,L,L**2]):
            f = coeffs(a,b*q,c,16)
            for n in range(17):
                assert abs(f[n]) <= major[n]*L**n
                U = size(major,q,n)
                assert size(f,q,n) <= U*L**n
                bounds += 1
                if n not in (0,1,4,8,16):
                    continue
                H = r*n
                w = H+13
                X = 1<<w
                R = q**(n+1)
                Z = X**n
                mod = X*Z
                h = sum(q**(n-i)*f[i]*X**i for i in range(n+1))
                d = h*pow(R,-1,mod)%mod
                Y,rem = divmod(d-1,Z)
                num,check = divmod(h-R*(rem+1),Z)
                assert check == 0 and abs(num) <= U*2**H
                tail,y = divmod(Y,1<<H)
                z,check = divmod(num-R*y,1<<H)
                assert check == 0 and abs(z) <= U+R
                assert (R*tail-z)%(1<<(w-H)) == 0
                assert tail == (d-1)>>(w*n+H)
                assert (z%p == 0) == (f[n]%p == 0)
                shifts += 1
                units += z%p != 0
print(bounds, "coefficient bounds,", shifts, "double shifts,", units, "units")
