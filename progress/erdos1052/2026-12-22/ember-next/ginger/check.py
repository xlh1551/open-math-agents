"""Small arithmetic regressions. No witness of a failure is assumed or produced."""
from math import gcd

if not __debug__:
    raise SystemExit("Use enabled assertions")

def decode(e,u):
    positive = e%8 in (1,7)
    v = 1 << ((u+3)//2)
    term = 2+14*2**(e%4)+(2**(e%8//2)+(14 if positive else 1))*2**((u%8+3)//2)
    K = e**3*(90+16*term)%120
    signed = 3+(1<<u)+(-v if positive else v)
    return max(0,signed-e*K)%(120*e),K,signed

def bits(u,q,i):
    x = 0
    for j in range(i):
        if (2**u*x*x+1-x*q)%(2**(j+1)):
            x += 2**j
    return x

if __name__ == "__main__":
    checks = 0
    for e in range(109,600,6):
        if gcd(e,120)!=1:
            continue
        for u in range(15,65,2):
            q,K,signed=decode(e,u)
            if e%8==1:
                assert K==90
            if signed<e*K:
                continue
            k=(signed-q)//e
            assert q+e*k==signed and k%120==K and e*k%8==2
            assert q%8==1
            checks+=1
    for u in range(1,10):
        for q in range(1,64,2):
            # Compare with every residue at 10 bits.
            roots = [r for r in range(1024) if (r*q-(1<<u)*r*r-1)%1024==0]
            assert roots == [bits(u,q,10)]
    print("Signed residue checks",checks,"and 288 exhaustive small lifting checks passed")
