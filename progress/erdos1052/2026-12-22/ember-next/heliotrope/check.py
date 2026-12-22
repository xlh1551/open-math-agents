"""Check both reciprocal placements and the k < v case."""
def val(a):
    assert a > 0
    return (a & -a).bit_length()-1


odd = even = initial = 0
for v in range(4, 65, 4):
    A = 1 + (1 << v)
    for k in range(1, 8*v+1):
        if k % 4 == 0:
            continue
        K = 1 << k
        d0 = ((1+K)*pow(A, -1, 2*K)) % (2*K)
        n = k//v
        a, b = n*v, (n+1)*v
        C = 1 << a
        assert a < k < b
        for d in (d0, d0+2*K, d0+14*K, d0+(K << 42)):
            D = d-1
            assert val(A*d-1) == k
            if n%2:
                H, rem = divmod(C+1, A)
                assert rem == 0 and 0 < 2*H < C
                assert (d+C+K-H)%(2*K) == 0
                assert val(D+C+1-H) == k
                assert not (D >> (a-1)) % 2
                assert val((D >> a)+1) == k-a
                odd += 1
                continue
            r = b-k
            H, rem = divmod(C-1, A)
            assert rem == 0 and (b//v)%2 == 1
            R = C-H
            assert A*R == 1+(1 << b)
            X, low = divmod(D, K)
            assert X%2 and low == R-1 < K//2
            assert (A*d-1) == K*(A*X+(1 << r))
            if k < v:
                assert b == v and d == 1+K*X
                initial += 1
            else:
                assert k > 2*v
            even += 1
print(odd, "odd quotients,", even, "even quotients including", initial, "below v")
