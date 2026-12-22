"""Exact checks on synthetic inputs. The Lean proof covers all admissible failures."""


def v2(x):
    assert x
    return (abs(x) & -abs(x)).bit_length() - 1


def residues():
    count = 0
    isolated = 0
    for u in range(1, 36, 2):
        B = 1 << u
        for n in range(3, 40):
            precision = 2*n + u + 3
            M = 1 << precision
            for odd in range(1, 128, 2):
                d = 1 + (odd << n)
                q = (B*d + pow(d, -1, M)) % M
                delta = q - B - 1
                assert v2(delta) == n
                assert (d-1+delta) % (1 << (n+min(n, u))) == 0
                if n+2 <= u:
                    assert (d-1+delta) % (4 << (2*n)) == 1 << (2*n)
                    isolated += 1
                count += 1
    return count, isolated


def cycles():
    found = []
    for u in range(4):
        for j in range(4):
            for length in range(4):
                if (2**u*((2**j-1)**2-1)-2**length) % 15 == 0:
                    found.append((u, j, length))
    assert found == [(u, 2, (u+3) % 4) for u in range(4)]
    return found


def boundary():
    total = 0
    for u in range(1, 20, 2):
        B = 1 << u
        X = 1 << 11
        m = u+2
        for diff in range(1, X):
            num = B*(X+diff)**2
            q, residue = divmod(num, X*X)
            if not residue:
                continue
            q += 1
            a = q-B-2
            if a <= 0:
                continue
            l = a.bit_length()
            if (l-m) % 4 != 1:
                continue
            v = m-l
            assert v >= 3
            assert (diff << (v-2)) < X < (diff << (v+1))
            i = 11-(diff.bit_length()-1)
            assert v-1 <= i <= v+1 and i % 4 != 1
            total += 1
    return total


if __name__ == "__main__":
    print("Residue tests and isolated bits", residues())
    print("Modulo 15 cycles", cycles())
    print("Boundary comparisons", boundary())
