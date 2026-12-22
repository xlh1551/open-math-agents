"""Test the small-width inequalities at the limiting permitted orders."""
lower=upper=0
for g in range(3,400,2):
    for u in range(1,2*g+1,2):
        e=146*u+1
        l=(u+g)//2-1
        assert 2*u*u+4*u*l<(3*e+u)*g
        lower+=1
        if g>=5 and u<=g+2:
            l=(e+u)//2-1
            assert 2*u*u+4*u*l<(3*e+u)*g
            upper+=1
print("small-width lower and upper trials",lower,upper)
