"""Cross-check the integer ranges in Hibiscus. Run with python3 -B counts.py."""
from collections import Counter


def admissible(a, u, h):
    v, j, e = 4*a+u, a+u, 2*a+u
    g, r, t = e+4-4*h, u-a, a+2-h
    if min(g, h) < 3 or h > a+1 or h%2 == 0 or u%2 == 0:
        return False
    if j < 2*h+2 or 3*h > j+4 or (h >= 5 and 3*h > j+3):
        return False
    if not v*g <= u*u < v*(g+2):
        return False
    if 0 < r < a and 4*t < a:
        return False
    if a < r <= 2*a and 5*t <= a:
        return False
    if 2*a < r and 6*t < a:
        return False
    if 0 < 2*r <= a:
        if 4*a > 2*r+13*t+1:
            return False
        if min(r, a-2*r) >= max(2*r+13*t+1-4*a, 4*t+3-a):
            return False
    return True


def check_grid():
    triples = []
    counts = Counter()
    for a in range(2, 309):
        for u in range(1, 4*a, 2):
            e, v = 2*a+u, 4*a+u
            # Independent ceiling formula, scanning all odd gaps even when a > 44.
            h = (v*(e+4)-u*u+4*v-1)//(4*v)
            if not admissible(a, u, h):
                continue
            if h != a+1-a*(4*a-u)//(2*v):
                raise ArithmeticError("Height mismatch")
            if a > 44 and not 0 < 2*(u-a) <= a:
                raise ArithmeticError("Gap mismatch")
            triples.append((a, u, h))
            for delta in range(1, 2**(a+2-h), 2):
                counts[a] += 1
                if (2**e+1) % (2**a+delta) == 0:
                    raise ArithmeticError((a, u, h, delta))
    print(len(triples), "triples and", sum(counts.values()), "odd offsets with no divisors")
    if len(triples) != 49 or sum(counts.values()) != 30015:
        raise ArithmeticError("Unexpected count")


def check_equality():
    hits = []
    count = 0
    for h in (3, 5, 7, 9):
        e = 4*h-1
        for a in range(h-1, 2*h):
            for delta in range(1, 2**(a+2-h), 2):
                count += 1
                d, rem = divmod(2**e+1, 2**a+delta)
                if rem == 0:
                    hits.append((h, a, delta, d))
                    if d%3 == 1:
                        raise ArithmeticError(hits[-1])
    print(count, "small equality cases and", len(hits), "divisor with excluded quotient")
    if hits != [(7, 9, 1, 261633)]:
        raise ArithmeticError("Unexpected exceptional divisor")


if __name__ == "__main__":
    check_grid()
    check_equality()
