"""Independent check of sizes at both T endpoints, retaining the factor 12."""
from random import Random
rng=Random(3421)
for _ in range(20000):
    B=rng.randrange(0,80)
    n=rng.choice((1,1<<B,rng.randrange(1,(1<<B)+1)))
    m=7*B+13+rng.choice((0,rng.randrange(0,100)))
    H,P=1<<m,1<<(m-B)
    L=2*n+1
    for T in (1,H**3-1):
        C=6*n**3*(T-1)+6*n*n*L*H+L*(4*L-n)*(4*L-2*n)*H**3-3*n*L*(3*L-n)*H**2
        assert 0<12*C<8192*n**3*H**3<=P**4
print('cubic size endpoints 40000')
