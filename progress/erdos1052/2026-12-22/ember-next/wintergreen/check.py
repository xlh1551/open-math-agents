"""Independent integer checks of block recovery and the final estimates."""
from math import isqrt
from random import Random

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def weight(x):
    assert x >= 0
    return x.bit_count()


def credit(word, a, f):
    return 0 if (word >> a) % 512 else f - 6


def recovery(R, L, f, blocks, word):
    # A synthetic legal word with the single-block gap restriction.
    # This test does not assume it arises from a unitary perfect number.
    r = weight(R)
    M = L - f - 1
    assert L > 4*f + 3 and r == 4*len(blocks) + 1
    assert weight(15*R) <= r + 3
    for i in range(L):
        if (R >> i) & 1:
            assert weight(15*R - (1 << i)) <= r + 6
    P = (R-1) % (1 << M)
    a = 1
    S = V = 0
    partial = False
    for b in blocks:
        if b >= M:
            break
        assert a <= b
        length = min(4, M-b)
        partial |= length < 4
        if b <= a+f+2:
            delta, U = 0, 1 << b
        else:
            c = L - (b-a-2)//2
            y = (R % (1 << c)).bit_length()-1
            t = L-y
            assert a+t+1 <= b <= a-1+2*(t+1)
            assert (R >> y) & 1
            delta = 1 << (b+y)
            U = (1 << b) - (1 << (b-t-1))
        assert weight((15*R << b)-delta) <= r+6
        U += ((1 << length)-2) << b
        assert 0 < U < (1 << (b+4)) and U % (1 << a) == 0
        if b-a >= 9:
            assert credit(word, a, f) == f-6 and credit(word, b+4, f) == 0
        assert 2*(b+4)+credit(word, b+4, f) <= 2*a+4*weight(U)+f+14+credit(word, a, f)
        assert V & U == 0
        V += U
        S += delta
        a = b+4
    assert S + (V << (L+1)) == P << (L+1)
    assert S <= R*R
    assert 4*weight(R*R-S) <= 4*r+(r+6)*(r-1)
    assert 8*max(0, P.bit_length()-1)+16 <= 16*weight(V)+(f+14)*(r-1)+4*f
    return S > 0, partial


def cases():
    rng = Random(1052)
    total = changed = clipped = 0
    for f in (6, 7, 10, 14, 17, 22, 30):
        for _ in range(5000):
            a = 1
            blocks = []
            long = False
            for _ in range(rng.randint(4, 17)):
                zeros = rng.randint(0, 8 if long else 2*f+5)
                b = a+zeros
                blocks.append(b)
                a, long = b+4, zeros >= 9
            L = a + rng.randint(1, min(8, f))
            if L <= 4*f+3:
                continue
            R = 1 + sum(15 << b for b in blocks)
            if any(L+1-(R % (1 << c)).bit_length() > max(f+1, 2*(L-c)+1)
                   for c in range(1, L+1)):
                continue
            change, clip = recovery(R, L, f, blocks, R-1+(15 << L))
            total += 1
            changed += change
            clipped += clip
    assert changed and clipped
    return total, changed, clipped


def scale():
    checked = 0
    for s in range(19, 513):
        for e in (max(524599, 1 << s), (1 << (s+1))-1):
            for g in sorted({3, 4, 7, (s-12)//2, s-12, e//16384}):
                u = min((e-1)//223, (g+isqrt(g*g+24*e*g))//4)
                if 2*u*u >= (3*e+u)*g:
                    u -= 1
                if g == 3:
                    u = min(u, (9+isqrt(81+12*e))//2)
                    assert u*u <= 3*e+9*u
                r = isqrt(e//g)
                assert 2*u*u < (3*e+u)*g and 223*u < e and 16384*g <= e
                assert g*r*r <= e < g*(r+1)**2
                assert 8*r*r+(u+g+100)*r+43*u+31*g < 4*e+60
                checked += 1
    return checked


print("Block recoveries, nonzero subtractions, split blocks", cases())
print("Endpoint contradictions", scale())
