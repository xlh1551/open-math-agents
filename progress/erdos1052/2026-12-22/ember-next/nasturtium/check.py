"""Check synthetic odd lifts independently of the Lean proof."""
from itertools import product

def coeffs(a, c):
    # Iteratively solve F = 1 + aXF + cX²F² coefficient by coefficient.
    f = [1]
    for i in range(4):
        f.append(a*f[i] + c*sum(f[j]*f[i-1-j] for j in range(i)))
    assert f == [1, a, a*a+c, a**3+3*a*c, a**4+6*a*a*c+2*c*c]
    return f

def main():
    roots = short = long = deep = deeper = 0
    for n, t, A, j in product(range(4, 33), (1, 3, 5, 7, 9), range(7, 128, 8), range(4)):
        X = 1 << n
        M = X**5
        q = ((X-1)*pow(A, -1, 2*X))%(2*X) + j*2*X
        a, r = divmod(A*q+1, X)
        assert r == 0 and a%2
        u = 2*n+t
        c = (1 << t)*A*A
        B = 1 << u
        f = coeffs(a, c)
        d = 0
        qi = pow(q, -1, M)
        for _ in range(4):
            d = (1+B*d*d)*qi%M
        assert (d*q-1-B*d*d)%M == 0
        assert (d+A*sum(b*X**i for i,b in enumerate(f)))%M == 0
        roots += 1
        p = A.bit_length()
        m = max(q.bit_length(), (u+3)//2)
        g = 2*m-u
        assert g >= 3
        L = 1 << (p+m-n)
        assert a <= L and 8*c <= L**2
        if 3*p+2*m < 3*n:
            assert A*f[2] < X
            deep += 1
        if 4*p+3*m < 4*n:
            assert A*f[3] < X and t+3 <= n and 7 <= n
            deeper += 1
        x = d-1
        for i,b in enumerate(f):
            assert x%2 == 0 and (x+1+A*b)%X == 0
            if i == 3:
                short += 1
            if i == 4:
                long += 1
            if A*b >= X:
                break
            assert x%X == X-1-A*b
            x //= X
    cases = survivors = 0
    for n,A,a,t in product(range(1,5),range(15),range(15),range(1,5)):
        cases += 1
        f = coeffs(a, 2**t*A*A)
        if all((1+A*b-2**n)%15 == 0 for b in f[:3]):
            assert A == 0 and n == 4
            survivors += 1
    print(roots, "roots,", short, "four blocks,", long, "five blocks,", deep, "first fits,", deeper, "second fits")
    print(cases, "residue rows,", survivors, "pass all three tests")
    assert min(roots, short, long, deep, deeper, survivors) > 0

if __name__ == "__main__":
    main()
