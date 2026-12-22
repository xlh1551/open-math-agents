"""Integer checks for the two different bit lengths in the proof."""
def log(x):
    return max(0, x.bit_length()-1)

windows = fits = 0
for w in list(range(1, 180)) + [10**6, 2**50, 2**400]:
    for t in [1,3,11,35,109]:
        for g in [3,5,27,77]:
            H = 2*(g+t+1)
            u = 2*w+t
            m = (u+g)//2
            s = 2*w//H
            assert s == w//(g+t+1) and H*(s//2) <= w
            e = max(146*u+1, ((2*u*u)//g-u)//3 + 1)
            e += (e-u)%2
            j = (e-u)//2
            assert 2*u*u < (3*e+u)*g
            assert 2*(w//H)*w <= j
            fits += 1
            for L in [0,1,5,15,100]:
                a = L+5
                assert a+H <= a*H and m <= a*H-2+w
                words = 2**23*40**(a-2)//33**(a-2)
                if s//2 >= a+words+a-2:
                    assert H*words <= w and 2*words*w <= j
                period = min(2**L, words)  # both Q and the sample count bound the period
                n = 2*(a-2)+2+log(period)
                assert n <= 3*a
                count = 2**23*40**n//33**n
                upper = period*(34*a+2*count)
                assert period*(34*a*H+2*count)//H <= upper
                assert 324*log(upper) <= 16888+295*a
                windows += 1
print(fits, "area checks and", windows, "two-scale estimates")
