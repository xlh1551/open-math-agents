"""Independent arithmetic tests for Kerria. No Lean assumptions."""
from math import gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def primes(n):
    marks = bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if marks[p]:
            marks[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if marks[p]]

def divisors(e,ps):
    for p in ps:
        if p*p>e:
            break
        if e%p==0:
            yield p
            while e%p==0:
                e//=p
    if e>1:
        yield e

def check_y(y):
    ps=primes(y)
    P=prod(ps)
    Q=prod(p for p in ps if p%4==3)
    M=16*P
    assert 0<Q<=P<=4**y and P%Q==0
    assert 16*Q*(32768*4**y)+1<2**(4*y+20)
    roots=set()
    # Incrementally solve x(x+1)=0 modulo each prime-power block.
    mod=32
    roots.update((0,31))
    for p in ps[1:]:
        roots={x+mod*k for x in roots for k in range(p)
               if (x+mod*k)%p in (0,p-1)}
        mod*=p
    assert mod==M and len(roots)==2**len(ps)
    assert len({gcd(x,M) for x in roots})==len(roots)
    if y<=7:
        assert roots=={x for x in range(M) if x*(x+1)%M==0}
        factors=primes(64*M+1)
    seen=set()
    for root in roots:
        for j in range(1,64):
            x=root+j*M
            e=x*x+x+1
            assert M<=x<64*M and M<e<2**(4*y+20)
            assert (e-1)%M==0 and e%16==1 and e%6==1 and gcd(e,P)==1
            assert e not in seen
            seen.add(e)
            if y<=7:
                assert all(p>y and p%6==1 and pow(x,3,p)==1 and x%p!=1
                           for p in divisors(e,factors))
    assert len(seen)==63*2**len(ps)
    print("y, prime count, roots, exponents, min, max",y,len(ps),len(roots),len(seen),min(seen),max(seen))
    return len(seen)

def check_gap():
    ps=primes(1000)
    for i in range(1,10001):
        b=4*i-1
        p=next(p for p in divisors(b,ps) if p%4==3)
        assert p<=b
        for t in range(1,16,2):
            h=65537
            g=t+16*i
            e=g+4*h-4
            assert e%16==t and (e-t)==4*(h+b)
            assert (e-t)%p!=0 and g>=t+4*p+4
    print("80000 checks of the missing prime argument")

if __name__=='__main__':
    check_gap()
    print("Sum of family sizes",sum(check_y(y) for y in [3,5,7,11,13,17,19,23,29,31]))
