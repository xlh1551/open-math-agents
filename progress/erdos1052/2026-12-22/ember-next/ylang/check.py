"""Check the reconstruction on synthetic rows. These are not PoppyBad witnesses."""

def v2(d):
    return (d & -d).bit_length() - 1

def log(n):
    return n.bit_length() - 1

def decode(E, D, code):
    a = v2(D)
    (j, high), (t, low), z, bit, key = code
    s = log(E + (D << j)) + bit
    r = t - 1 + log(key)
    u = s + r
    C = 3 + (1 << u) + (1-2*z)*(1 << ((u+3)//2))
    # Read q from d at t bits, then k from ek.
    # For odd D only parity is needed here. Otherwise E is already odd.
    T = 1 << t
    k0 = (C - pow(low+1, -1, T)) * pow(E | 1, -1, T) % T
    k = ((key - (1 << log(key))) << t) + k0
    # All positions have the same d at a+1 bits. Extend using high.
    M = 2 << a
    d0 = pow(C-E*k, -1, M)
    d = d0 + high*M
    v = (C - pow(d, -1, M << j) - E*k) % (M << j)
    assert v % M == 0 and v2(D*k) == a+1
    i = (1 << j) + ((v//M) * pow(D*k//M, -1, 1 << j)) % (1 << j)
    return i, k, s, r

def rows():
    total = 0
    for E in (0, 1, 8, 71, 1023, 2**127-7):
        for D in (1, 2, 3, 12, 32, 192, 1024, 33 << 83):
            a = v2(D)
            b = 8
            seen = {}
            for i in range(1, 129):
                e = E+D*i
                if e % 2 == 0:
                    continue
                j, s = log(i), log(e)
                bit = s-log(E+(D << j))
                assert 0 <= bit <= 1 and a+j <= s
                for r in range(3, b+1):
                    u = s+r
                    t = min(a,r)+1
                    for k in range(2, 1 << (r+1), 4):
                        key = (1 << (r-t+1)) + (k >> t)
                        assert key < (2 << (b-min(a,b)))
                        for z in (0, 1):
                            q = 3+(1 << u)+(1-2*z)*(1 << ((u+3)//2))-e*k
                            if q <= 0:
                                continue
                            d = pow(q, -1, 1 << u)
                            high = ((d-1) >> (a+1)) % (1 << j)
                            code = ((j, high), (t, (d-1) % (1 << t)), z, bit, key)
                            assert decode(E, D, code) == (i,k,s,r)
                            assert seen.setdefault(code, i) == i
                            total += 1
    return total

def inequalities():
    assert 8*8*2**23*8*776057*40+33 <= 33*2**52
    assert 40**18 <= 33**18*2**5
    total = 0
    for w in range(161):
        for b in range(2*w+1):
            for a in {0, 1, b//2, max(0,b-1), b, b+1, 500}:
                R = min(a,b)
                v = 18*(52+b-R)+5*(w+R)
                assert v <= 18*(52+b)+5*w
                if 3*b <= 2*w:
                    assert v <= 936+17*w
                if b <= a:
                    assert v <= 3*(312+5*w)
                total += 1
    return total

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(rows(), "synthetic records decoded,", inequalities(), "power bounds checked")
