"""Independent prefix search by modular inversion. The Lean sieve is authoritative."""
from functools import lru_cache

@lru_cache(None)
def prefixes(n):
    if n<=0:
        return (0,)
    return tuple(2*i for i in prefixes(n-1))+tuple(16*i+15 for i in prefixes(n-4))

def bits(n,x):
    while n>3:
        if x%2==0:
            n,x=n-1,x//2
        elif x%16==15:
            n,x=n-4,x//16
        else:
            return False
    return True

def scan(u,w):
    B=1<<u
    W=1<<w
    survivors=[]
    for z in prefixes(w-3):
        a=1+8*z
        q=pow(a,-1,W)
        y=pow(q,-1,B*B)
        d=(y+B*y**3)%(B*B)
        assert (d*q-1-B*d*d)%(B*B)==0 and d%W==a%W
        if bits(2*u,d-1):
            survivors.append(q)
    return len(prefixes(w-3)),survivors

if not __debug__:
    raise SystemExit("Use assertions")

rows = total = 0
short = []
for u in range(3,52,2):
    w=(u+3)//2
    if u<=37:
        w=max(w,u-8)
    count,candidates=scan(u,w)
    for q in candidates:
        assert q*q<=4*(1<<u)
        short.append((u,w,q))
    rows+=1
    total+=count
assert short==[(3,3,1),(11,7,17)]
print("Rows, prefixes, eliminated by q^2 bound",rows,total,short)

# Independent direct enumeration of odd q for the smaller rows.
# No use of the prefix generator or the algebraic lift formula.
def direct(u,w):
    B=1<<u
    for q in range(1,1<<w,2):
        d=1
        for i in range(1,2*u):
            if (d*q-1-B*d*d)%(1<<(i+1)):
                d+=1<<i
        assert (d*q-1-B*d*d)%(B*B)==0
        if d%8==1 and bits(2*u,d-1):
            yield q

tested=0
for u in range(3,26,2):
    w=max((u+3)//2,u-8)
    assert sorted(direct(u,w))==sorted(scan(u,w)[1])
    tested+=1<<(w-1)
print("Odd q tested by direct one-bit extensions",tested)
