"""Exercise the last exponent comparison, including the tight ends of its interval."""
from random import Random
rng = Random(10522512)
cases = [0, 0]
for _ in range(55000):
    s = rng.randrange(19, 630)
    u = 45*s + rng.choice([1, 2, rng.randrange(3, 200000)])
    g = rng.choice([s-12, rng.randrange(3, s-11)])
    v = rng.choice([(u-1)//4, u//5, rng.randrange((u+16)//7+1, (u-1)//4+1)])
    v -= (v-u) % 2
    m = (u-v)//2
    D = (7*v-u)//10
    A = (2*u+v-4*D+3*g)//12
    B = s//2
    assert D >= 0 and 10*D+u <= 7*v and 12*A+4*D <= 2*u+v+3*g
    assert 2*A+5*D+2*(B+2) < 2*min(m, 2*v)
    cases[m >= 2*v] += 1
print('Exponent checks passed', cases, 'for m < 2v and m >= 2v')
