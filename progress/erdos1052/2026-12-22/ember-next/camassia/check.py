R = {0,1,3,7}
P = (7,11,13,31,41)
S = {p:{x*x%p for x in range(p)} for p in P}
def high(h,k,x):
    return all((2**(h+k)-x)%p for p in P)
def end(h,k,y,t,w):
    return (k+t-1>=27 and (k+t-1)%4==w and (4*h+k+t-5)%6==1
            and y%8==0 and all(((y+1)**2+2**(k+2*h)*(y+1)-2**(k+3-t))%p
                               in S[p] for p in P))
def suffix(n,r):
    return (n%8==0 or (n%8 in (1,5,7) and r==0)
            or (n%8 in (2,6) and r==1) or (n%8==4 and r==3))
def walk(t,w):
    Q = [(h,x,y) for h in range(1,60,4)
         for x in range(4,8) for y in range(4)]
    hits = set()
    for k in range(2,116):
        A = []
        for h,x,y in Q:
            if (2**(k+1)-x-1)%15 not in R or not high(h,k,x): continue
            if x*x>=2**(k+2)*(y+1) or (x+1)**2<=2**(k+2)*y: continue
            if k+1>=t:
                r = (y+2**(k+1-t)*(2**t-2**w-1))%15
                if r not in R or k+1==t and not suffix(y,r): continue
            if k in (24,56):
                n = y >> (k+1-t)
                if (k==24 and x==2**24 and n==2**(t-3)) or (
                        t==11 and k==56 and x==31*2**52 and n==961):
                    hits.add((k,n))
                    continue
            assert not end(h,k,y,t,w), (h,k,x,y)
            A.extend((h,2*x+i,2*y+j) for i in (0,1) for j in (0,1))
        Q = A
        if not Q: break
    assert not Q
    print('T',t,'w',w,'last test',k,'prefixes',sorted(hits))
    return hits
assert walk(11,3)=={(24,256),(56,961)}
assert walk(12,1)=={(24,512)}
