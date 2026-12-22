"""Cancellation of signed subsums, and the three expanded coefficients."""
from itertools import product,combinations
from random import Random
from collections import Counter
stats=Counter()
for word in product(range(-2,3),repeat=6):
    terms=[c<<i for i,c in enumerate(word) if c]
    total=sum(terms)
    keep=next(t for n in range(len(terms)+1) for t in combinations(terms,n) if sum(t)==total)
    assert all(sum(t) for n in range(1,len(keep)+1) for t in combinations(keep,n))
    stats["words"]+=1
    stats["shortened"]+=int(len(keep)<len(terms))
rng=Random(1052)
for _ in range(10000):
    L=rng.randrange(1,48)
    u=rng.randrange(0,32)
    p=rng.randrange(0,13)
    l=rng.randrange(u+1)
    W=rng.randrange(1,(1<<p)+1,2)
    Q=rng.randint(-2**u,2**u)
    C,x,y=[rng.randint(-2**p,2**p) for _ in range(3)]
    Y=rng.randint(-2**u,2**u)
    D=rng.randrange(1<<L)
    Z=W*D-C+rng.randint(-19,19)*(1<<L)
    a,b,c=2**l,2**(l+1)*C+W*Q,2**l*C*C+W*Q*C+W*W*Y
    assert max(abs(a*x*y),abs(b*x),abs(c))<=2**(u+2*p+2)
    assert (a*Z*Z+b*Z+c-W*W*(a*D*D+Q*D+Y))%(1<<L)==0
    stats["polynomials"]+=1
print(dict(stats))
