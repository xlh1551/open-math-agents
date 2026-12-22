"""Finite consistency checks of the bounds in Myrtle, independent of Lean.
This only tests parameters. No n or d satisfying the candidate predicates is asserted.
"""
from math import isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def test(p, P, u, upper):
    e, gap = p * P, P - p
    B, T, X = 2**u, 2**gap, 2**((u + gap + 3) // 2)
    C = B if upper else 1
    if T*T > 2*p or (B*T > 2*p and (upper or B*T**3 > 2*p*p)):
        return False
    assert X*X == 8*B*T and X*T <= 4*p and C*T <= 2*p
    A = min(C, T)
    # The possible residue of q from d = 1 modulo e.
    q0 = (1+B+pow(2, e, e)*C-pow(2, e//2+(u+3)//2, e)) % e
    assert (q0+X-1-B-2*C*T) % p == 0
    assert (T*q0+X-T*(1+B)-2*C) % P == 0
    left = lambda q: gap*T*q + X*P*T + 2*C*p
    right = gap*T*(1+B) + 2*C*P*T*T + p*X
    assert (left(q0)-right) % (6*A*e) == 0
    assert 16*q0*q0 >= B*e
    for q in (0, isqrt((B*e-1)//16)):
        assert max(left(q), right) < 6*A*e
        if upper:
            assert left(q) < right
        else:
            assert (left(q)-right) % 4 == 2
    return True


if __name__ == "__main__":
    lower = upper = 0
    for p in range(3, 50000, 2):
        if not prime(p):
            continue
        for gap in range(2, 9, 2):
            P = p + gap
            if not prime(P) or p*P % 6 != 1 or p*P % 5 == 0:
                continue
            for u in range(1, 33, 2):
                lower += test(p, P, u, False)
                upper += test(p, P, u, True)
    print(lower, "lower and", upper, "upper parameter checks passed")
    p, P = 524341, 524347
    assert prime(p) and prime(P) and p*P == 274936630327
    for side in (False, True):
        print("Largest odd distance for", "upper" if side else "lower",
              max(u for u in range(1, 45, 2) if test(p, P, u, side)))
