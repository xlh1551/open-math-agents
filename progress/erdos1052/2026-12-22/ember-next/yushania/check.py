"""Search all prefixes, allowing short words to end before the depth limit."""
R = {0,1,3,7}
primes = (7,11,13,31,41)
squares = {p:{i*i%p for i in range(p)} for p in primes}
def node(t,w,h,k,p,n):
    c=k+1-t
    return (p*p < (n+1)<<(k+2) and n<<(k+2) < (p+1)**2
            and (2**(k+1)-p-1)%15 in R
            and all((2**(h+k)-p)%r for r in primes)
            and (c<0 or (n+((2**t-2**w-1)<<c))%15 in R))

def endpoint(t,w,h,k,n):
    q=n+1
    return (k+t-1>=27 and (k+t-1)%4==w and n%2==0 and (k<t+2 or n%8==0) and
            all((q*q+2**(k+2*h)*q-2**(k+3-t))%r in squares[r] for r in primes))

def check(t,w):
    rows=[(h,p,n) for h in range(1,60,4) for p in range(4,8) for n in range(4)]
    count=0
    for k in range(2,45):
        rows=[(h,p,n) for h,p,n in rows if node(t,w,h,k,p,n)]
        assert not any(endpoint(t,w,h,k,n) for h,p,n in rows)
        count+=len(rows)
        if not rows:
            print("T",t,"e mod 4",w,"extinct by",k,"survivors summed over depths",count)
            return
        rows=[(h,2*p+i,2*n+j) for h,p,n in rows for i in range(2) for j in range(2)]
    raise AssertionError((t,w,len(rows)))

for t,w in ((10,1),(10,3),(11,1),(13,3),(14,1),(14,3)):
    check(t,w)
# Verify the conversion from T to the gap and the residue table.
for w,short,excluded,target in [(1,{8},{10,11,14},{10,18,20}),
                                (3,{3,7},{10,13,14},{0,8,16,18})]:
    offsets = short | (set(range(10,15))-excluded)
    assert {2*t-6 for t in offsets} == target
    for t in offsets:
        for m in range(max(8,28-t),101):
            u=m+1-t
            g=m+t-1
            if u<=0 or u%2!=1 or g%4!=w:continue
            assert g-u-4 == 2*t-6
            if u<3: assert m<t+2
    print("Remaining gaps below 24 for e mod 4 =",w,sorted(target))
