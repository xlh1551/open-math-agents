"""Bounded arithmetic for Yellowbells. The synthetic q tests do not assume Data."""
from math import gcd, isqrt


def log2(x):
    assert x>0
    return x.bit_length()-1


def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))


def ivy_mod(w):
    if w<4:
        return set(range(1<<w))
    return {2*z for z in ivy_mod(w-1)} | {16*z+15 for z in ivy_mod(w-4)}


def exclude():
    checks = tiny = 0
    masks = []
    for t in (1,3,5):
        w=2*t+1
        V=1<<t
        M=1<<w
        mask={z%M for z in ivy_mod(w+3)}
        assert pow(1+V,-1,M)-1 == V*(V-1)
        assert V*(V-1) not in mask
        for z in mask:
            assert ((1+z)*(1+V)-1)%M
        masks.append((w,len(mask),V*(V-1)))
        for u in range(1,150,2):
            F=1<<((t+u)//2+1)
            A=1+(1<<u)+V
            for sig in (1,-1):
                q=A-sig*F
                if u<=39:
                    assert q<1<<42
                    tiny+=1
                else:
                    assert q%M==1+V
                    assert (pow(q,-1,M)-1) not in mask
                    checks+=1
    for u in range(1,40,2):
        for t in range(1,36,2):
            A=1+(1<<u)+(1<<t)
            F=1<<((t+u)//2+1)
            assert F<=A and A+F<1<<42
    print('Ivy (bits,allowed,forbidden)',masks,'large exclusions',checks,'small exclusions',tiny)


def signs():
    periods=phases=rows=aligned=uniform=clips=ratio=0
    directions=set()
    for p in range(7,300,2):
        if not prime(p):
            continue
        for den in (1,2,6,10,14):
            L,rem=divmod(p-1,den)
            if rem or L%2 or pow(2,L,p)!=1:
                continue
            periods+=1
            for m in (1,2,3,5,6,7,9,13):
                for t in (1,3,5,7,15,35):
                    r=m*L+t
                    e=p*r
                    if e%6!=1 or not e%5:
                        continue
                    N=(e-t)//2
                    sig=1 if pow(2,N,p)==1 else -1
                    assert pow(2,N,p)==sig%p
                    align=sig==1 and N%4==0
                    if den==1 and m%2 and p%4==1:
                        assert align
                    phases+=1
                    for upper in (False,True):
                        for u in (1,3,7,13,15,21,23,39,41,65):
                            U=1<<u
                            C=U if upper else 1
                            A=1+U+(C<<t)
                            F=1<<((t+u)//2+1)
                            target=1+U+pow(2,e,15)*C-pow(2,e//2+(u+3)//2,15)
                            q=(A-sig*F)%p
                            q+=p*((1+U-q)*pow(p,-1,8)%8)
                            q+=8*p*((target-q)*pow(8*p,-1,15)%15)
                            low=U<<36 if upper else 1<<42
                            # For u>39 below, only congruence and decoding are tested.
                            q+=120*p*(max(low,A+F)//(120*p)+1)
                            assert q>low and (q-target)%15==0 and (q-1-U)%8==0
                            x=q+(F if sig>0 else 0)
                            y=A+(F if sig<0 else 0)
                            c,rem=divmod(x-y,p)
                            assert rem==0 and 0<c*p<q
                            if upper or t>=3:
                                assert c%8==0
                                floor=8
                            else:
                                assert c%8==((2 if u==1 else -2)*p)%8
                                floor=6 if u>=3 and p%4==1 else 2
                            if align:
                                assert c%15==0
                                floor=120 if upper or t>=3 else 30
                                aligned+=1
                            assert c>=floor
                            if upper or u<=39:
                                if r*U<=4096*p*floor**2:
                                    assert 1<<(log2(e)+u) <= 4096*(p*floor)**2
                                    ratio+=1
                            if t>=7 or upper:
                                continue
                            R=1+uniform%13
                            M=1<<R
                            d=1
                            for j in range(1,R):
                                if (U*d*d+1-d*q) & (1<<j):
                                    d+=1<<j
                            assert (d-1)%min(8,M)==0 and (U*d*d+1-d*q)%M==0
                            v=min(u,2*R)
                            z=p%M
                            f=1<<(t//2+(v+3)//2)
                            X=(d*f if sig>0 else 0)+(d*d<<v)+1
                            Y=d*(1+(1<<v)+(1<<t)+(f if sig<0 else 0))
                            assert (X-d*x)%M==(Y-d*y)%M==(X-Y-d*z*c)%M==0
                            assert (den*(e%M)-z*(m*(z-1)+den*t))%M==0
                            directions.add((den>1,sig,t))
                            clips+=u>2*R
                            uniform+=1
                        rows+=10
    assert len(directions)==12
    print('Periods',periods,'phases',phases,'synthetic quotients',rows,'aligned',aligned,
          'ratio checks',ratio,'short lower rows',uniform,'clipped',clips,'directions',len(directions))


def cutoffs():
    count=0
    for cost in (5,7):
        for b in range(44):
            K=101-(cost-1)//2*b
            for t in (1,3,5):
                if t>=1<<(b+1) or (cost==7 and b==0):
                    continue
                for u in range(1,220-cost*b,2):
                    assert K>=0 and u+b+2<=2*K+19
                    a=(1178-b-2+1)//2
                    assert max(t,u)<=a+K
                    count+=1
    for m,den,t,point,floor in ((5,1,3,23,120),(9,1,5,21,120),(7,2,1,15,6)):
        assert t*den<m and m*(1<<point)<=4096*den*floor**2
        assert m*(1<<(point+2))>4096*den*floor**2
    print('Lower 256-bit cutoffs',count,'pointwise thresholds',3)


def aligned_cutoffs():
    # The divisibility test for the half-period corollary is stronger
    # than simply asking p to be 1 modulo 16.
    primes = cases = 0
    for p in range(17,5000,16):
        if not prime(p) or pow(2,p//4,p)!=1:
            continue
        primes+=1
        for m in range(12):
            for t in range(1,36,2):
                r=m*(p//2)+t
                N=(p//4)*(2*r+m)
                assert 2*N+t==p*r and N%4==0 and pow(2,N,p)==1
                cases+=1
        for u,floor in ((20,30),(24,120)):
            r=7*(p//2)+1
            assert (1<<u)*r<=4096*floor**2*p
            assert 7*(1<<u)<=8192*floor**2<7*(1<<(u+1))
    assert primes>0
    count=0
    for m in range(3,1000,2):
        for t in range(3,min(35,m)+1,2):
            u=log2(58982400//m)
            assert 2**u*m<=4096*120**2<2**(u+1)*m
            assert u<=39
            count+=1
    print('Quarter-period primes',primes,'alignments',cases,'integer cutoffs',count)


def certificate(n,F,ell,a):
    assert F*F>n and (n-1)%F==0
    assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//ell,n)-1,n)==1


def examples():
    for den,m,A,t,u in ((1,5,2146864,3,209),(1,9,5713786,5,203),(2,7,6507,1,203)):
        if den==1:
            X=7**215
            L=4*A*X
            p=1+L
            r=m*L+t
            z=(r-1)//(t-1)
            assert r-1==(t-1)*z
            certificate(p,X,7,2)
            certificate(z,X,7,3 if t==3 else 2)
            certificate(r,z,z,2)
        else:
            X=3**374
            L=12*A*X
            p=1+2*L
            r=m*L+t
            certificate(p,X,3,2)
            certificate(r,X,3,7)
        e=p*r
        a,s=log2(p),log2(e)
        b=log2(max(m,t))
        K=101-(den+1)*b
        assert p%8==1 and pow(2,L,p)==1
        assert e%6==1 and e%5 and (e-u)%4==2
        assert s>1177 and p>2**590 and r>2*p and r%p>768 and r%8 in (3,5)
        assert u+(3+2*den)*b<=219 and s+u<=2*a+2*K+19
        if den==1:
            N=(e-t)//2
            assert N%4==0 and pow(2,N,p)==1
        print('Prime pair',m,'over',den,'offset',t,'bits',a+1,log2(r)+1,'s',s,'lower u',u)


if __name__=='__main__':
    exclude()
    signs()
    cutoffs()
    aligned_cutoffs()
    examples()
