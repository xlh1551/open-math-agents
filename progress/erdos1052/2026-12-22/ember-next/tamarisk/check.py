"""Arithmetic behind the shifted quotient and the phase restriction."""
identities = small = 0
for u in range(3, 16, 2):
    M = 1 << u
    for D in range(1,400,2):
        value = 1 + M*D*D
        for q in range(3,300,2):
            if value % q:
                continue
            d = value//q
            for w in range(u//2+1,u+1):
                A = d%(1 << w)
                if d == A:
                    continue
                n = ((d-A) & -(d-A)).bit_length()-1
                X = (d-A) >> n
                v = 2*n-u
                L = A*(A*q-2)
                assert n >= w and X%2 and v > 0
                assert (d+L) % M == 0
                Y = (d+L)//M
                assert d*Y == A*A*D*D + (X*X << v)
                assert Y%2
                identities += 1
                if L < M:
                    assert Y-1 == (d-1)//M
                    small += 1
assert small > 0
phases = set()
for u in range(1,201,2):
    for j in range(4):
        D = (2**j-1)%15
        q = (1+2**u*D*D)%15
        if (1+q-2-2**u)%15 == 0:
            phases.add(j)
assert phases == {1}
print(identities, "shifted identities,", small, "short corrections, possible phases", phases)
