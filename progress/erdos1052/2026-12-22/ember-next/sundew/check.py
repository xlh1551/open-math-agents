"""Check the signed quotient identity and the logarithmic estimates on integers."""
def log(x):
    return max(0,x.bit_length()-1)

signs = set()
count = 0
for a in range(5, 31):
    for c in [-15,-7,-1,1,3,9,15]:
        e = (1 << a) + c
        L = (abs(c)-1).bit_length()
        for u in range(a+2, 3*a+1):
            if not u%2:
                continue
            r = u-a
            w = min(a,r)
            for g in [3,5,7,31]:
                m = (u+g)//2
                B = max(L+r, m)
                for X in [-(1 << ((u+3)//2)),1 << ((u+3)//2)]:
                    for delta in [-6,-2,2,6]:
                        k = (1 << r)-delta
                        if k <= 0:
                            continue
                        q = 3 + (1 << u) - e*k - X
                        if not 0 < q < (1 << m):
                            continue
                        assert e*delta == c*(1 << r) + q + X - 3
                        assert (1 << a) <= e*abs(delta) < (4 << B)
                        assert a <= B+1
                        small = 3+c*delta
                        assert (q-small) % (1 << w) == 0
                        assert abs(small) <= 1 << (L+B+4-a)
                        signs.add((c>0,X>0,delta>0))
                        count += 1
# q = 3 + 2^a delta - c k - X is negative for the eighth pattern.
assert len(signs) == 7 and (True,True,False) not in signs

tests = 0
for a in [2,3,4,5,16,63,128,10**6,2**100,2**1000]:
    for r in [2,3,a//2,a-1,a,a+1,2*a,4*a]:
        u = a+r
        for g in [3,7,15,99,101]:
            if (u+g)%2:
                continue
            for L in [0,1,5,30,a]:
                B = max(L+r,(u+g)//2)
                if a > B+1:
                    continue
                w,t = min(a,r),abs(a-r)
                x = u+g+2*L+2-2*a
                assert x >= L and t <= x+g+2 and L+B+9-a <= x+8
                S = w//(g+t+1)
                assert a <= (S+2)*(2*g+3)*(x+1)
                assert log(a) <= log(S)+log(2*g+3)+log(x+1)+3
                if 324*log(S) <= 16888+295*(L+B+9-a):
                    assert 2*a+log(a) <= u+g+2*L+log(2*g+3)+67
                tests += 1
for z in range(5000):
    assert 324*z+29 <= 29*(1 << z)+900
print(count,"signed identities covering seven sign patterns,", tests, "size cases and 5000 logarithmic thresholds")
