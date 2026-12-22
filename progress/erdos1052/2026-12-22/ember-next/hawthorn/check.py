"""Independent checks of the dyadic estimates. Uses synthetic inputs only."""
from itertools import product


def check():
    lower = upper = tight = exact = small = 0
    for a in range(8, 65):
        X = 1 << a
        samples = {31*X//32, 33*X//32, X, X-1, X+1}
        for k in range(max(8, (a+6)//2), a+1):
            step = 1 << k
            samples.update({X + z*step for z in (-2, -1, 1, 2)
                            if 32*abs(z)*step <= X})
        for y, sign, t in product(sorted(samples), [-1, 1], range(0, a+8)):
            R = y * sign
            assert 31*X <= 32*y <= 33*X
            W = X << t
            if t:
                T = abs(1 - (R << t))
                B = 1 << (2*t-1)
                Q = B + T*T
                assert 128*B <= W*W
                assert 3*W*W+4 <= 4*Q and 8*Q <= 9*W*W
                upper += 1
            k = (y & -y).bit_length()-1
            if k < 8 or 2*k < a+5:
                continue
            T = abs((1 << t) - R)
            Q = 1+2*T*T
            u = 2*t+1
            w = k+1+min(k, t+1)
            assert (Q-(1 << u)-1) % (1 << w) == 0
            lower += 1
            exact += int(y == X)
            if Q >= 723*y*y:
                assert 18*y <= (1 << t)
                assert 3*(1 << u)+4 <= 4*Q and 8*Q <= 9*(1 << u)
                continue
            if (1 << (w+min(w,u)+1)) >= 4*Q:
                continue
            assert t+6 <= a
            assert 3*(2*X*X)+4 <= 4*Q and 8*Q <= 9*(2*X*X)
            tight += 1
    for k in range(8):
        y = 1 << k
        assert y <= 180 and 4*y*y < (1 << 17)
        small += 1
    print("Upper interval", upper)
    print("Lower divisibility, exact among them, final band", lower, exact, tight)
    print("Small exponents", small)


if __name__ == "__main__":
    check()
