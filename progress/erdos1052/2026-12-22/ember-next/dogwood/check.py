"""Test the early factorization and trailing orders independently."""
if not __debug__:
    raise SystemExit("Enable assertions")

def valuation(x):
    assert x > 0
    return (x & -x).bit_length()-1

early = tails = vals = 0
for u in range(5,22,2):
    for n in range(1,u//2+1):
        for A in (1, 31, 61, 91):
            for X in range(3,90,6):
                d = A+2**n*X
                for D in range(3,901,3):
                    M = 2**u*D**2+1
                    q,rem = divmod(M,d)
                    if rem or q <= 1:
                        continue
                    L = A*A*q-2*A
                    K = X*X+2**(u-2*n)*A*A*D*D
                    assert d*(d+L) == 2**(2*n)*K and K%2
                    Y,r = divmod(d+L,2**(2*n))
                    assert not r and Y%2 and d*Y == K
                    assert q%3 == d%3 == A%3 == 1 and Y%3 != 1
                    early += 1
                    if L<2**(2*n):
                        assert (d-1)//2**(2*n)==Y-1
                        tails += 1
# Force short L by first choosing a quotient with v2(q-1) = n.
for n in range(3,11):
    for u in range(2*n+1,2*n+12,2):
        for b in range(3,2**n,6):
            q = 1+(2**n)*b
            for D in range(3,3000,3):
                d,rem = divmod(2**u*D**2+1,q)
                if rem:
                    continue
                L = q-2
                X = (d-1)//2**n
                Y,r = divmod(d+L,2**(2*n))
                assert X%2 and d == 1+2**n*X and L < 2**(2*n)
                assert not r and Y%2 and Y%3!=1 and (d-1)//2**(2*n) == Y-1
                assert d*Y == X**2+2**(u-2*n)*D**2
                tails += 1
                break
for u in range(7,72,2):
    for g in range(3,u+1,2):
        for a in range(3,(u+g+3)//4):
            for multiplier in (1,7,19,31,99):
                d = 1+15*(2**a)*multiplier
                q = pow(d,-1,2**u)
                e = 2**(u+3)+multiplier
                for sign in (-1,1):
                    k = (3+sign*2**((u+3)//2)-q)*pow(e,-1,2**u)%2**u
                    assert k%4 == 2
                    assert a == valuation(d-1) == valuation(q-1) == valuation(e*k-2)
                    assert 4*a < u+g
                    vals += 1
assert early and tails and vals
print("Early identities, short tails, synthetic order triples",early,tails,vals)
