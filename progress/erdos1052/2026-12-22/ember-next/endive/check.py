"""Independent integer arithmetic for the prefix and cofactor tests."""
if not __debug__:
    raise SystemExit("Run with assertions enabled")

R = {0,1,3,7}

def prefix_rows(k, phases, offsets):
    high, shape, raw, thin = 0, 0, set(), set()
    for p in range(2**k,2**(k+1)):
        if not all((2**(i+1)-1-(p >> (k-i)))%15 in R for i in range(k+1)):
            continue
        high += 1
        for n in range(p*p//2**(k+2), ((p+1)**2-1)//2**(k+2)+1):
            shape += 1
            for w in phases:
                for t in offsets:
                    v = k+1-t
                    if not all(((n >> (v-c)) + 2**c*(2**t-2**w-1))%15 in R
                               for c in range(v+1)):
                        continue
                    row = (w,t,n)
                    raw.add(row)
                    N = n >> v
                    y = (N+2**t-2**w-1)%15
                    if any((a+1)%8 == N%8 and all((a >> i)%15 in R for i in range(4))
                           for a in range(y,120,15)):
                        thin.add(row)
    return high, shape, raw, thin

def legal(bits,z):
    while bits>=4:
        step = 4 if z&1 else 1
        if step==4 and z%16!=15:
            return False
        z >>= step
        bits -= step
    return True

def possible(N,r):
    b = 2**15
    for a in range(1,b,8):
        if not legal(15,a-1):
            continue
        y = (N-pow(a,-1,b))%b
        v = y+b*((r-y)*pow(b,-1,15)%15)
        if all((v >> c)%15 in R for c in range(16)):
            return True
    return False

if __name__ == "__main__":
    high, shape, raw, thin = prefix_rows(8,(1,3),range(10))
    print("High prefixes, intervals, distinct triples before and after mod 8",
          high,shape,len(raw),len(thin))
    assert (high,shape,len(raw),len(thin)) == (19,29,32,12)
    keep = set()
    for w,t,n in thin:
        N = n >> (9-t)
        if possible(N,(N+2**t-2**w-1)%15):
            keep.add((w,t,n))
    print("Triples after the 15-bit filter",sorted(keep))
    assert keep == {(3,3,64),(3,3,71),(3,7,64),(1,8,64),(1,9,64),(1,9,241),(1,9,248)}
    assert 472*65<=120*256 and 2**17<472**2 and 2**15<240**2
