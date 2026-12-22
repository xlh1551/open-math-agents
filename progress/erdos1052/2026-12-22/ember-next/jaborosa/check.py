from itertools import product
stats=[0,0,0]
for g,n in product(range(3,16),range(1,16)):
    for u in range(2*g+1,(3*n+6)*g+1,2):
        for right in (0,1):
            J=(2*n+1+2*right)*g
            F=J+2*(n+1)*g
            for m in range(max(0,(u+5-J)//2),min(u//2+1,(n+1)*g)):
                if (2*m+J-u)%4:continue
                A=(2*m+J-u)//4
                C=(n+1)*g-A
                if not (A>0 and C>0):continue
                if m>=3 and 3*m+3<=u and u+2*m>=F:continue
                w=u-m if right else m
                if w>=u:continue
                j=n*u+w
                e=2*j+u
                D=(3*e+2*u)*g-2*u*u
                if D<=u*g:continue
                if 4*m<u or (4*e+u)*g>3*u*u:continue
                assert 3*g<u and m>=3
                assert F<=u+2*m and F+4*m+2<=3*u
                l=min(m+1,u-2*m)
                assert F+2<=u+2*l
                assert 3*m+2>=u
                stats[int(right)]+=1
# Exact test of the polynomial congruence in both coordinates.
for a in range(1,120,2):
    for b in range(1,120,2):
        t=1+a*b
        m=(t&-t).bit_length()-1
        t>>=m
        for v in range(1,10):
            q,r=divmod((a*a<<v)+b*b,t)
            if r:continue
            z=t*a*a
            assert q*z+(t<<(m+1))==1+(t*t<<(2*m))+(a**4<<v)
            assert (q*z-1)%(1<<min(m+1,v))==0
            stats[2]+=1
print(stats)
