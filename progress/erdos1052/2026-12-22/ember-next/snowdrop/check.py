"""Integer checks on the rate, rounding, short windows and examples."""
K = 484*2**23
assert 2**574 <= K**18 < 2**575
assert 40**18 <= 2**5 * 33**18
def log(x):
    return x.bit_length()-1

windows = 0
for a in range(5, 257):
    for m in range(2, a-1):
        r = a-m
        upper = 2**23 * 40**m // 33**m
        # The largest admissible card and period cover the two monotone tests.
        short = 2*(a + upper + m)-1
        long = upper * (12*r+484)
        assert 33**r*(12*r+484) <= 484 * 40**r
        assert 33**a*max(short, long) <= K*40**a
        assert 18*log(max(short, long)) <= 574+5*a
        windows += 1

for z in range(33, 5000):
    # Largest integer a for which the logarithmic bound could fail.
    a = (18*z - 575)//5
    assert 16*a + 40 <= z*z <= 2**z
for p in range(5000):
    a = (6*2**p).bit_length()
    assert 574 + 5*a == 589 + 5*p

def least_gap(z):
    old = max(3, (4*z-63)//7 + 1, (324*z-17773+294)//295)
    new = max(3, (18*z-589+4)//5)
    assert 589 + 5*new >= 18*z
    assert new == 3 or 589 + 5*(new-1) < 18*z
    return old, new

for z in range(5000):
    least_gap(z)
assert least_gap(64) == (28,113)
A = 2**40+1
assert 18*44 <= 574+5*(12*A).bit_length() < 18*45
assert (2**87)**4 < 2**44*(12*A)**7 <= (2**88)**4
assert 324*87 <= 16888 + 295*(12*A).bit_length()
print(windows, "window pairs, 4967 size cutoffs, 5000 offsets and 5000 gap roundings")
print("At z = 64 the signed lower bound improves from %d to %d" % least_gap(64))
