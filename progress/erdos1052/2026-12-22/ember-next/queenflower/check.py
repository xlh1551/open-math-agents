"""Check signed reduction and inverse identities on synthetic data."""
from itertools import product
from math import gcd

def main():
    rows = reduced = units = plus = minus = 0
    for w,t,g,P,f in product(range(1,17), range(1,10,2), (3,5,7,11), range(-63,64,2), (1,3,5,7,11)):
        X = 1 << w
        u = 2*w+t
        m = (u+g)//2
        q = (1 << m) - f
        if q < 1:
            continue
        d = pow(q,-1,X)
        signed = (P*q + X//2)%X-X//2
        Q = abs(signed)
        assert Q%2 == 1
        p = P if signed > 0 else -P
        h = gcd(Q,p)
        assert h%2 == 1
        y = p//h
        z = Q//h
        assert (y*q-z)%X == 0 and (z*d-y)%X == 0
        assert abs(y) <= abs(P) and z <= Q
        L = (max(abs(P),Q)-1).bit_length()
        a = L+5
        H = 2*(g+t+1)
        assert abs((y*q-z)//X).bit_length() <= a*H
        rows += 1
        reduced += h>1
        if z == 1:
            assert (d-y)%X == 0
            units += 1
            plus += y>0
            minus += y<0
        for sign in (-1,1):
            ek = 3+(1<<u)-q+sign*(1<<((u+3)//2))
            assert (P*(3-ek)-signed)%X == 0
    assert plus and minus and reduced
    print(rows, "signed rows,", reduced, "cancellations,", units, "unit cases,", plus, "positive,", minus, "negative")

if __name__ == "__main__":
    main()
