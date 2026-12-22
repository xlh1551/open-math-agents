"""Independent small modular roots. No global witness is assumed."""
from itertools import product

def check():
    count = separated = prime = 0
    for w in range(4, 25):
        X = 1 << w
        for u, A, h in product(range(w | 1, 3*w+1, 2), range(1, min(192, X), 2), range(4)):
            B = 1 << u
            M = 1 << min(3*w, u+w)
            q = pow(A, -1, X) + h*X
            z = A*q-1
            F = A*(1-z+z*z+B*A*A)
            assert z%X == 0 and 0 < F <= A**3*(q*q+B)
            d = A
            qi = pow(q, -1, M)
            for _ in range(3):
                d = (1+B*d*d)*qi%M
            assert (q*d-1-B*d*d)%M == 0
            assert d == F%M
            count += 1
            if A%15 == 1:
                separated += 1
                assert F%15 != 1
            if w <= (u+3)//2:
                for sign in (-1, 1):
                    ek = B+3+sign*(1 << ((u+3)//2))-q
                    assert (1+A*ek-3*A)%X == 0
                    prime += 1
    print(count, "synthetic roots,", separated, "residue obstructions,", prime, "signed equation checks")

if __name__ == "__main__":
    check()
