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

def square(k,t,F,n,r):
    q = n+1
    return (q*q + pow(2,k+2*F,r)*q-pow(2,k+3-t,r))%r in {b*b%r for b in range(r)}
def search(a,t,w):
    high = (7,11,13,31,41)
    Q=[(256,64,range(1,60,4))]
    seen=1
    hits=0
    for k in range(9,51):
        fresh=[]
        for p,n,hh in Q:
            for x in (2*p,2*p+1):
                if k==a and x!=2**k:continue
                if k==a+1 and x!=2**k+1:continue
                G=[l for l in hh if all((pow(2,l+k,r)-x)%r for r in high)]
                if not G:continue
                for y in (2*n,2*n+1):
                    if not possible(w,t,k,x,y):continue
                    fresh.append((x,y,G))
                    if k+t-1<27 or (k+t-1)%4!=w or y%8:continue
                    hits+=1
                    assert not any(all(square(k,t,l,y,r) for r in (7,31)) for l in G)
        Q=fresh
        seen+=len(Q)
        if not Q:break
    assert not Q
    print('a, T, terminal depth, retained prefix pairs, terminal checks',a,t,k,seen,hits)
    return hits

if __name__ == '__main__':
    assert all(pow(2,60,r)==1 for r in (7,11,13,31,41))
    for t,w,expected in ((3,3,6),(7,3,8),(8,1,3)):
        assert sum(search(a,t,w) for a in [8,12])==expected
