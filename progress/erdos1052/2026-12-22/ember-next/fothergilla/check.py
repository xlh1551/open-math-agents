"""Reproduce both finite prefix implications by pruning binary paths."""
from itertools import product

R={0,1,3,7}
P=(7,11,13,31,41)
assert all(pow(2,60,p)==1 for p in P)
def walk(phases,depth,ones):
    Q={(l,r,0,0) for l,r in phases}
    rejected=[]
    for i in range(1,depth+1):
        A=set()
        for l,r,x,z in Q:
            for X,Z in product((2*x,2*x+1),(2*z,2*z+1)):
                if i==1 and X!=1:continue
                if not (31*X<32*(Z+1) and 32*Z<=31*(X+1)):continue
                if ((1<<i)-1-X)%15 not in R or Z%15 not in R:continue
                if (Z+1)%11==0 or (Z+1)%13==0:continue
                if any((31*2**(r+i)+X-2**(l+4+r+i))%p==0 for p in P):continue
                if (4+r+i)%12==9 and Z%8==0:
                    rejected.append(Z%7)
                    assert Z%7 in (0,1)
                A.add((l,r,X,Z))
        Q=A
    print('Depth',depth,'survivors',len(Q),'endpoint residues mod 7',sorted(set(rejected)))
    assert Q and all(X>>(depth-ones)==2**ones-1 for l,r,X,Z in Q)
    return {(l,r) for l,r,x,z in Q}
assert walk(product((1,13,37),range(0,60,4)),52,49)=={(1,0),(13,24)}
assert walk([(1,0)],298,297)=={(1,0)}
assert not {3,5}&{z*z%7 for z in range(7)}
