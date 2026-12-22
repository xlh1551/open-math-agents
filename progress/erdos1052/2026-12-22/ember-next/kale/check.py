"""Independent check by testing forbidden substrings in padded 17-bit words."""
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def possible(n, sign, k, i, E):
    lower = k*n**i//256**(i-1)-E
    upper = k*(n+1)**i//256**(i-1)+E
    assert 0 < lower <= upper < 131072
    for z in range(lower,upper+1):
        raw = format((sign*z)%131072, "017b")
        if not any(bad in raw for bad in ["010","0110","01110"]):
            return True
    return False

counts = [0]*4
for n,chi,sgn in product(range(256,512),[-1,1],[-1,1]):
    counts[0]+=1
    for i,row in enumerate(((chi,1,2,2),(sgn,9,3,6),(chi,11,4,18)),1):
        if not possible(n,*row):
            break
        counts[i]+=1
assert counts == [1024,188,26,0],counts
print("Rows initially and after each block",counts)

cases=0
badblock=[0,0,0]
for u in (39,55,79,119,191,257,401):
    B=2**u
    w=(u+3)//2
    V=2**w
    for h in range((u-21)//8+1):
        H=2**h
        mu=(u+w+4*h+10)//2
        M=2**mu
        assert mu<=u
        samples = {H+1 if H>1 else 1,(3*H//2)|1,2*H-1}
        if h == 10:
            samples.update([1425,1987])
        if h == 12:
            samples.update([5039,5063,5719])
        for N in sorted(samples):
            n=256*N//H
            for chi,sgn in product([-1,1],repeat=2):
                P=sgn*N
                X=chi*V
                q0=(pow(P,-1,M)-X)%M
                upper=(B//256-1-q0)//M
                if upper<0:
                    continue
                for m in sorted({0,upper//2,upper}):
                    q=q0+m*M
                    T=P*(q+X)-1
                    assert q%2 and 0<256*q<B and T%M==0
                    S1=P+P**2*X
                    S2=S1+P*(9*P**2*B-T)
                    S3=S2+P**2*X*(11*P**2*B-2*T)
                    d=0
                    qi=pow(q,-1,M*M)
                    for _ in range(3):
                        d=(1+B*d**2)*qi%(M*M)
                    assert (d*q-1-B*d**2)%(M*M)==0
                    assert (d-S1)%M==(d-S2)%(M*V)==(d-S3)%(M*M)==0
                    found=False
                    for j,(k,i,E,sg,S,R) in enumerate(((1,2,2,chi,S1,V),
                            (9,3,6,sgn,S2,B),(11,4,18,chi,S3,B*V))):
                        D=R*H**i//256
                        assert abs(sg*(S-1)-k*N**i*R)<=(E-1)*D
                        y=(S-1)//D
                        assert (d-1)//D%131072==y%131072
                        assert k*n**i//256**(i-1)-E <= sg*y <= k*(n+1)**i//256**(i-1)+E
                        raw=format(y%131072,"017b")
                        if not found and any(t in raw for t in ("010","0110","01110")):
                            badblock[j]+=1
                            found=True
                    assert found
                    cases+=1
print(cases, "synthetic lifts, first forbidden block counts",badblock)
assert (cases,badblock)==(3506,[1885,1567,54])
