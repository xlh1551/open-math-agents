#!/usr/bin/env python3
"""Finite cross-checks for the Limonium exception sets and integer bounds."""
from fractions import Fraction
from math import gcd


def check(test, witness):
    if not test:
        raise AssertionError(witness)


def make_words(n):
    """Compare the block recurrence with extending the digit test one bit at a time."""
    words = [{0}, {0, 1}, {0, 2, 3}, {0, 4, 6, 7}]
    direct = {0}
    for k in range(1, n+1):
        m = 1 << k
        if k >= 4:
            words.append({2*x for x in words[k-1]} | {16*x+15 for x in words[k-4]})
        direct = {x+b for x in direct for b in (0, m//2)
                  if any((x+b+m*v) % 15 == 0 for v in (0, 1, 3, 7))}
        check(direct == words[k], ('words', k))
    return words


def solve(R, u, L, T):
    """Enumerate odd residues by reducing each linear congruence by its gcd."""
    mod, limit = 1 << u, 1 << R
    found = set()
    for c in range(1, 1 << L):
        g = gcd(mod, c)
        if gcd(mod, T) != g:
            continue
        step = mod//g
        root = (T//g)*pow(c//g, -1, step) % step
        check(root % 2 and (root*c-T) % mod == 0, (u, c, T))
        found.update(range(root, limit, step))
    check(len(found) <= 1 << (R-u+L-1), ('fiber', R, u, L, T))
    return found


def small_fibers():
    for u in range(1, 9):
        R = u+1
        for L in range(1, u+1):
            plain = [set() for _ in range(1 << u)]
            for r in range(1, 1 << R, 2):
                for c in range(1, 1 << L):
                    plain[(r*c) % (1 << u)].add(r)
            for T, expected in enumerate(plain):
                check(solve(R, u, L, T) == expected, ('direct', R, u, L, T))
    print('Small product congruences agree for every target and 1 <= L <= u <= 8.')


def levels(words):
    exceptional = set()
    print('R | words | largest fiber by branch | exceptions at this level | union through R')
    for i in range(4):
        u, L = 23+2*i, i+2
        mod, V = 1 << u, 1 << ((u+3)//2)
        check((15*(1 << L))**2 > 1 << (u-12), ('multiplier', i))
        current = set()
        maxima = [0, 0, 0]
        for x in words[u-3]:
            A = 8*x
            D = A+1
            q = pow(D, -1, mod)
            rows = [(3*D, 15*D, V*D+1), (V*D+1, 15*D, 3*D), (0, 15, A+V)]
            for branch, (X, B, Y) in enumerate(rows):
                T = (Y-X)*pow(B, -1, mod) % mod
                check((15*T-(V+q-3, 3-V-q, A+V)[branch]) % mod == 0, (u, x, branch))
                hit = solve(u, u, L, T)
                maxima[branch] = max(maxima[branch], len(hit))
                current.update(hit)
        check(len(current) <= 3*len(words[u-3])*(1 << (i+1)), ('level', i))
        # Lift the previous union through two new bits, then deduplicate overlaps.
        exceptional = {r+b*(mod//4) for r in exceptional for b in range(4)} | current
        check(all(r < mod and r % 2 for r in exceptional), ('odd', u))
        check(4000*len(exceptional) <= 59*mod, ('union', u))
        print(u, len(words[u-3]), maxima, len(current), len(exceptional), sep=' | ')


def bounds(words):
    F = [1, 2, 3, 4]
    for n in range(4, 541):
        F.append(F[n-1]+F[n-4])
        check(2*21**n*F[n] <= 3*29**n, ('recurrence', n))
    check(list(map(len, words)) == F[:len(words)], 'initial word sizes')
    check(21*29**3+21**4 <= 29**4, 'growth inequality')
    check(68*882*9*29**20 <= 41*2**23*21**20, 'level inequality')
    rate = Fraction(841, 882)
    infinite = 9*Fraction(29, 21)**20 / (1 << 23) / (1-rate)
    check(infinite < Fraction(1, 68), 'infinite sum')
    check(Fraction(1, 68)+Fraction(1, 65536) < Fraction(59, 4000), 'combined')
    for R in range(1, 541):
        tiny = 0 if R < 45 else 1 << ((R+13)//2)
        if R >= 45:
            check(1 << (R+12) <= tiny*tiny, ('small primes', R))
        check(65536*tiny <= 1 << R, ('tiny set', R))
        tail = 0
        for i in reversed(range((R-23)//2+1)):
            u = 23+2*i
            local = 3*F[u-3]*(1 << (R-u+i+1))
            check(68*882**(i+1)*local <= 41*(1 << R)*841**i, ('level', R, i))
            tail += local
            check(68*882**i*tail <= (1 << R)*841**i, ('tail', R, i))
        odd = 1 << (R-1)
        check(10000*(odd-tail-tiny) >= 9705*odd, ('odd proportion', R))
    print('Integer estimates checked for every R from 1 through 540.')


if __name__ == '__main__':
    data = make_words(26)
    small_fibers()
    levels(data)
    bounds(data)
