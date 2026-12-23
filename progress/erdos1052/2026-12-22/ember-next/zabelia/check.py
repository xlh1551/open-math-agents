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
    for k in range(2,19):
        rows=[(h,p,n) for h,p,n in rows if node(t,w,h,k,p,n)]
        if k==18:break
        for h,p,n in rows:
            if endpoint(t,w,h,k,n):
                assert k>=15 and n==49*2**(k-6)
                print("Earlier endpoint",t,k,h,p,n)
        rows=[(h,2*p+i,2*n+j) for h,p,n in rows for i in range(2) for j in range(2)]
    # Depth 18 has exactly two pairs.
    found={(p,n) for h,p,n in rows}
    assert found=={(458752,200704),(458760,200711)}
    print("Depth 18",t,len(rows),found)
check(12,3)
check(13,1)
for m in range(15,129):
    centre=49*2**(m-6)
    for y in range(8):
        q=centre+y+1
        assert 16*(q-centre)**2 <= q+centre
