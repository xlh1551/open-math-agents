"""Follow both rounded quantities at once using exact integer inequalities."""
R = {0, 1, 3, 7}

def possible(w, t, k, p, n):
    scale = 2**(k+2)
    c = k+1-t
    return (p*p < scale*(n+1) and scale*n < (p+1)**2
            and (2**(k+1)-p-1)%15 in R
            and (n+2**c*(2**t-2**w-1))%15 in R)

def walk(w, t, roots, last):
    layer = {(p,n) for p in range(256,512) for n in roots if possible(w,t,8,p,n)}
    yield 8, layer
    for k in range(9, last+1):
        layer = {(p,n) for a,b in layer for p in (2*a,2*a+1)
                 for n in (2*b,2*b+1) if possible(w,t,k,p,n)}
        yield k, layer

for w,t,roots,last in [(1,9,[64,241,248],17),(3,3,[71],27),(3,3,[71],25)]:
    steps = dict(walk(w,t,roots,last))
    if last==25:
        assert {n for p,n in steps[last]}=={9402623}
        assert all(n%2 for p,n in steps[last])
    else:
        assert not steps[last]
    print('Checked', (w,t,roots,last), [len(s) for s in steps.values()])
