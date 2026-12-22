"""Exercise a first failure with and without a common factor."""
from math import gcd

def first_failure(Q,L,p,a,b,c):
    f = [1,-a]
    n = 0
    while L*p*f[n]%Q**(n+1)==0:
        n += 1
        assert n < 2*L.bit_length()
        if n == len(f):
            f.append(-a*f[-1]+c*sum(f[i]*f[n-2-i] for i in range(n-1))-b*Q*f[-2])
    assert n > 0 and L**3%Q**(n+1)==0
    return n

def main():
    cases = common = nonsquare = positions = returns = 0
    for l in range(2,17):
        L = 2**l-1
        for Q in range(3,min(180,L+1),2):
            if L%Q:
                continue
            for p in (1,5,-3):
                if gcd(p,Q)!=1:
                    continue
                for a in range(-10,11):
                    for b in (-1,0,2):
                        n = first_failure(Q,L,p,a,b,2*p*p)
                        cases += 1
                        common += gcd(a,Q)!=1
                        nonsquare += L*L%Q**(n+1)!=0
        for D in (L*L,L**3):
            z = 1
            inv = pow(2**l,-1,D)
            initial = L*inv%D
            for i in range(1,130):
                z = z*inv%D
                delta = (z-z*inv)%D
                assert (delta+i*L*L)%D == initial
                positions += 1
                if delta == initial:
                    returns += 1
                    assert (pow(2,i*l,D)-1)**2%D == 0
    assert first_failure(3,3,1,3,0,2)==2 and 9%27
    assert nonsquare and common and returns
    print(cases,"first failures,",common,"nonunit coefficients,",nonsquare,"require a cube")
    print(positions,"positions,",returns,"returns checked")

if __name__ == "__main__":
    main()
