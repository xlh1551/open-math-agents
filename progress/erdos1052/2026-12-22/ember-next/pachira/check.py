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
def test(l,w,t,a,k,p,n):
    if not possible(w,t,k,p,n):return False
    if any((p-2**(l+k))%r==0 for r in (7,11,13,31,41)):return False
    if k==a and p!=2**a:return False
    if k==a+1 and p!=2**k+1:return False
    if k==50:return True
    if (k+t-1>=27 and (k+t-1)%4==w and n%8==0 and
        all(square(k,t,l,n,r) for r in (7,31))):return True
    return any(test(l,w,t,a,k+1,2*p+i,2*n+b) for i in range(2) for b in range(2))

for w,t in [(1,8),(3,3),(3,7)]:
    for a in (8,12):
        heights = [l for l in range(60) if l%4==1]
        assert all(not test(l,w,t,a,8,256,64) for l in heights)
    for m in range(19,2049):
        if m+t-1 < 27 or (m+t-1)%4!=w: continue
        assert m>=20 and 8<=m
        for k in range(8,min(m,50)):
            for n in (2**k-1,2**k+1,2**m-1,2**m-2):
                b = n >> (m-k)
                c = n >> (m-k-1)
                assert c in (2*b,2*b+1)
    print('Checked both lengths and the prefix steps for T =',t)
