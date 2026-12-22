"""Independent finite checks for the seven-factor argument, outside Lean."""
from math import isqrt
from random import Random

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def check_reduction():
    # Exhaust the linear congruence, including noninvertible coefficients.
    cases = hits = 0
    for T in range(1, 97):
        U = T+1
        for B in range(1, 97):
            R = isqrt(B*T)
            if R*R != B*T:
                continue
            for q in range(1, 33):
                for a in range(U):
                    cases += 1
                    if (2*R*a+B-q*a-3*q*R) % U == 0:
                        hits += 1
                        left = (4*B+q*q)*a + 3*q*q*R
                        right = 2*B*R + 7*B*q
                        assert (left-right) % U == 0
    return cases, hits

def check_identities():
    rng = Random(1052)
    for _ in range(20000):
        T = rng.randint(1, 5000)
        U = T + 1
        q, a, z = (rng.randint(1, 10000) for _ in range(3))
        R, B = T*z, T*z*z
        Y = R + U*a
        diff = Y**2 + B - q*(Y+R*T**3)
        reduced = U*a*a + 2*R*a + B + q*R*T - q*a - q*R*(T**2+1)
        assert diff == U*reduced
    return 20000

def check_scales():
    count = 0
    for v in range(9363, 500000, 2):
        e = 7*v
        if e < 65536:
            continue
        s = e.bit_length()-1
        u = (e-1)//146
        m = (u+s)//2
        w = max(u,m)
        # Worst case for the upper inequality. Use u=0 on the right
        # for a uniform check of the lower one.
        assert 3+w <= v//2
        assert 6+5*w+(v+u)//2 < v
        count += 1
    return count

if __name__ == "__main__":
    print("Residue cases and hits", *check_reduction())
    print("Polynomial identities", check_identities())
    print("Exponent bounds", check_scales())
