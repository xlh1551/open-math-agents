"""Test Yellowwood's reconstruction and exponent accounting on synthetic rows."""
from math import isqrt
from random import Random


def bits(r):
    return (5*r+17)//18


def arithmetic():
    assert 40**162 <= 33**162 * 2**45
    total = 0
    for w in range(513):
        K = bits(2*w)
        assert 45*(4*w-K) <= 155*w
        assert 162*(57+K)+45*(2*w-K) <= 9338+155*w
        assert K <= w
        distinct = set()
        for r in range(2*w+1):
            k = bits(r)
            assert 2*w-K+k >= r
            assert max(0, (r-12)//2-k) <= w-K
            assert (k, r%4) not in distinct
            distinct.add((k, r%4))
            total += 1
    assert 9338+162+155+45 == 9700
    return total


def rows():
    rng = Random(1052)
    total = high_used = same_prefix = same_residue = 0
    for w in (6, 12, 16, 24, 32, 48, 64):
        for D in (1, 2, 3, 12, 1024, 33 << 83):
            y = D.bit_length()
            a = (D & -D).bit_length()-1
            cut = 3*w+y-bits(2*w)
            for E in ((1 << (cut+2))-D*(1 << (w-1))+1,
                      (1 << (cut+11))+(1 << (cut+9))+1):
                seen, prefixes, partial = {}, {}, {}
                for _ in range(240):
                    i = rng.randrange(1 << w)
                    if (E+D*i) % 2 == 0:
                        i ^= 1
                    e = E+D*i
                    s = e.bit_length()-1
                    assert e % 2 and s > cut and s >= w+a
                    for r in sorted({3, w, 2*w-1, 2*w}):
                        u = s+r
                        b = s+bits(r)
                        m = s+(r-12)//2
                        t = max(0, m-b)
                        assert b >= w+y+r and t <= w-bits(2*w)
                        M = 1 << (bits(r)+3)
                        for sign in (0, 1):
                            C = 3+(1 << u)+(1-2*sign)*(1 << ((u+3)//2))
                            # Sample k with 2^(m-2)<q=C-ek<2^m.
                            lower = (C-(1 << m))//e+1
                            upper = (C-(1 << (m-2))-1)//e
                            lower += (2-lower) % 4
                            if lower > upper:
                                continue
                            for k in {lower, lower+M, lower+4*((upper-lower)//8)}:
                                if k > upper:
                                    continue
                                q = C-e*k
                                assert 0 < k < 1 << (r+1) and k % 4 == 2
                                assert 1 << (m-2) < q < 1 << m
                                d = pow(q, -1, 1 << u)
                                low = ((d-1) >> (a+1)) % (1 << w)
                                if t:
                                    V = isqrt((q << (m+2))-1)
                                    assert V*V < q << (m+2) < V*V+(8 << m)
                                    z = (2 << t)-(V >> b)-1
                                    assert 0 <= z < 1 << t
                                    high_used += 1
                                else:
                                    assert q < 1 << b
                                    z = 0
                                prefix = (t, z, sign, s%2, r%4, M+k%M)
                                old = prefixes.setdefault(prefix, (s, r, k, i, q))
                                assert old[:3] == (s, r, k)
                                assert abs(old[4]-q) < (1 << b)+2
                                if old[3] != i:
                                    same_prefix += 1
                                if partial.setdefault(prefix[2:], k) != k:
                                    same_residue += 1
                                assert seen.setdefault((low, prefix), i) == i
                                total += 1
    assert high_used and same_prefix and same_residue
    return total, high_used, same_prefix, same_residue


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Width and offset cases", arithmetic())
    print("Rows, nonempty high samples, indices separated by low sample,",
          "coefficients separated by high sample", rows())
