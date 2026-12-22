"""Independent checks on finite words, signed corrections and growth constants."""
from math import isqrt
from random import Random

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def slots():
    # It suffices to inspect maximal empty intervals. Both bounds weaken
    # if either endpoint is moved inwards.
    symmetric = asymmetric = 0
    for L in range(15):
        for mask in range(1 << L):
            marks = [i for i in range(L) if (mask >> i) & 1]
            r = len(marks)
            runs = list(zip([0]+[i+1 for i in marks], marks+[L]))
            left = max(b-2*a for a, b in runs)
            right = max(2*b-a-L for a, b in runs)
            for H in range(1, 6):
                if left < H and right < H:
                    assert (L+2*H)**2 < 9*(1 << r)*H**2
                    symmetric += 1
                if left < 2*H and right < H:
                    assert (L+3*H)**2 < 18*(1 << r)*H**2
                    asymmetric += 1
    return symmetric, asymmetric


def words():
    segments = error_sets = 0
    L = 10
    for x in range(1 << L):
        word = f"{x:010b}"[::-1]
        for p in range(1, 6):
            mismatch = (x ^ (x >> p)) % (1 << (L-p))
            for a in range(L+1):
                for b in range(a, L+1):
                    shifted = mismatch >> a
                    matches = shifted % (1 << max(0, b-a-p)) == 0
                    assert matches == (word[a:max(a, b-p)] == word[a+p:b])
                    if matches:
                        W = (1 << p)-1
                        T = W*(x % (1 << a))-(((x >> a) & W) << a)
                        assert (W*x-T) % (1 << b) == 0
                        assert max(abs(T), abs(-T), abs(-W-T)) <= 1 << (a+p)
                    segments += 1
            for z in range(1 << p):
                comparator = sum(((z >> (i % p)) & 1) << i for i in range(L))
                errors = x ^ comparator
                assert mismatch & ~(errors | (errors >> p)) == 0
                error_sets += 1
    return segments, error_sets


def pieces():
    # Enumerate every possible set of internal cuts and check the equivalence
    # between local periods on uncut intervals and a period on each piece.
    L = 8
    checked = 0
    for x in range(1 << L):
        word = f"{x:08b}"[::-1]
        periods = {}
        for a in range(L):
            for b in range(a+1, L+1):
                part = word[a:b]
                periods[a, b] = next(p for p in range(1, b-a+1)
                                     if part[p:] == part[:-p])
        for mask in range(1 << (L-1)):
            cuts = [0]+[i+1 for i in range(L-1) if mask & (1 << i)]+[L]
            cap = max(periods[a, b] for a, b in zip(cuts, cuts[1:]))
            for (a, b), need in periods.items():
                if not any(a < i < b for i in cuts):
                    assert need <= cap
            checked += 1
    return checked


def signed():
    total = 0
    rng = Random(1052)
    for _ in range(5000):
        L, p = rng.randint(8, 100), rng.randrange(24)
        magnitude = 1 << p
        W = rng.randrange(1, magnitude+1, 2)
        C = rng.randint(-magnitude, magnitude)
        coeff = [rng.randint(-magnitude, magnitude) if rng.random() < 0.17 else 0
                 for _ in range(L)]
        value = C+sum(c << i for i, c in enumerate(coeff))
        D = (value*pow(W, -1, 1 << L)) % (1 << L)
        running = C
        for a in range(L):
            if not coeff[a]:
                b = next((i for i in range(a, L) if coeff[i]), L)
                assert abs(running) <= 1 << (a+p)
                assert (W*D-running) % (1 << b) == 0
                total += 1
            running += coeff[a] << a
    return total


def scales():
    total = 0
    for s in range(19, 513):
        for e in (max(524599, 1 << s), (1 << (s+1))-1):
            for g in sorted({3, 7, (s-12)//2, s-12}):
                u = min((e-1)//223, (g+isqrt(g*g+24*e*g))//4)
                if 2*u*u >= (3*e+u)*g:
                    u -= 1
                H = (u+s)//2+2*s+7
                assert 100*(5*s+14)**2 <= e*g
                assert 9*H*H < 4*e*g
                r = s-(g.bit_length()-1)-7
                assert r >= 10
                assert 288*(1 << (r-1))*H*H <= e*e
                total += 1
    return total


print("Symmetric and asymmetric gap configurations", slots())
print("Segments and periodic comparisons", words())
print("Word partitions", pieces())
print("Signed truncations", signed())
print("Endpoint contradictions", scales())
