from itertools import product
stats=[0,0,0,0,0,0]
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
                k=6*n+((7 if right else 5) if u<=3*m+2 else (8 if right else 4))
                assert u*abs(3*e-k*u)<2*D
                assert J*u<=(e+u)*g and F*u<=(2*e+u)*g
                assert 2*(n+1)*g*u<=(e+u)*g
                if u<=4*m:
                    assert (F+4*m+2)*u<=(4*e+u)*g
                    stats[4]+=1
                stats[[4,5,7,8].index(k-6*n)]+=1
                stats[5]+=1
print(stats)
