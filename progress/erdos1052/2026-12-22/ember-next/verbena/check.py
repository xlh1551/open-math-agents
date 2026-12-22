"""Finite exploration using the necessary conditions in Verbena."""
def legal_low(x, width):
    while width >= 4:
        if x % 2 == 0:
            x >>= 1
            width -= 1
        elif x % 16 == 15:
            x >>= 4
            width -= 4
        else:
            return False
    return True

def search(k):
    primes = [p for p in (11, 13, 19, 29, 37) if p <= k+10]
    for p in primes:
        assert {pow(2,i,p) for i in range(p-1)} == set(range(1,p))
    limit = min(64, 2*k+8)
    cases = nodes = 0
    survived = []
    def branch(z, left):
        nonlocal cases, nodes
        if left < 0 or any((z+1) % p == 0 for p in primes):
            return
        if left > 0:
            branch(2*z, left-1)
            if left >= 4:
                branch(16*z+15, left-4)
            return
        if z % 8:
            return
        cases += 1
        A = z+1
        l = (z & -z).bit_length()-1
        v = 2*(l//2)+1
        I = pow(A, -1, 1 << 64)
        def tail(x,b):
            nonlocal nodes
            nodes += 1
            if any(((1 << b)-x) % p == 0 for p in primes):
                return
            M = min(limit, b+v)
            sq = ((A**3-1) + ((I*x*x) << v)) % (1 << M)
            assert A*(sq+1) % (1 << M) == (A**4+(x*x << v)) % (1 << M)
            if not legal_low(sq, M):
                return
            if M == limit:
                survived.append((A,x,b))
                return
            tail(x,b+1)
            tail(x+(15 << b),b+4)
        tail(15,4)
    branch(15,k-4)
    return cases,nodes,survived

if __name__ == "__main__":
    rows = [search(k) for k in range(8,42,2)]
    print(sum(r[0] for r in rows), "candidate words,", sum(r[1] for r in rows), "tail nodes")
    assert not any(r[2] for r in rows)
    c,n,s = search(42)
    print("42 bits:", c, "candidate words,", n, "tail nodes,", len(s), "survivors")
    print(s)
