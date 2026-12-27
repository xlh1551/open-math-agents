"""Check the marked cost argument's exact numerical comparisons."""
from fractions import Fraction as Q

z_values = (11,17,19,41,53,79)
small = 1 - 2*(Q(1,84)+Q(1,20))
strong = 1 - 2*(Q(1,84)+Q(1,66))
assert small >= Q(7,8)
assert strong >= Q(189,200)
print("Ratio floors", small, strong)
# The lower and upper envelope rule out d<=0 and d>=7.
assert Q(8193,8192*min(z_values)) < Q(7,8)
assert Q(8191*2**7,8192*max(z_values)) > 1
possible = []
for d in range(1,7):
    for z in z_values:
        upper = Q(8193*2**d,8192*z)
        lower = Q(8191*2**d,8192*z)
        if lower <= 1 and upper >= Q(7,8):
            possible.append((z,d,upper))
assert possible == [(17,4,Q(8193*16,8192*17))]
print("Remaining z, d and ratio ceiling", *possible[0])
assert possible[0][-1] < Q(189,200)


def U(d):
    return (2**d+1)//3


def H(d):
    return (2**(5*d)+1)//(11*(2**d+1))


cases = 0
for a in range(13,80,2):
    for k in range(3,36,2):
        b = k*a
        for fun, s in [(U,1),(H,4)]:
            if fun == H and b%5 == 0:
                continue
            F, rem = divmod(fun(b),fun(a))
            assert rem == 0
            x = 2**(s*(b-a))
            assert 8191*x <= 8192*F <= 8193*x
            cases += 1
print("Power comparisons passed for", cases, "quotients")
for k in range(1,200):
    assert k**6 <= 64 * 2**(2*(k-1))
    for x in range(2,200):
        assert (x*k+3)**6 <= (x+2)**6 * 2**(4*k-2)
assert 71**6 <= 64*4**6*2**19 < 72**6
print("For K at most 20 the exponent on p for e squared is at most 71")
