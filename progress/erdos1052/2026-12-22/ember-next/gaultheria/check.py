"""Directly test the high labels and the final divisor obstruction."""
from math import lcm
from itertools import product

def label(h,r,i):
    return 2**(h+4+r+i)-31*2**(r+i)-(2**i-1)
assert label(13,24,2)%61==0 and pow(2,60,61)==1
assert label(1,0,2)%61!=0

def phases(period,step,p,indices):
    assert pow(2,period,p)==1
    return {(h,r) for h,r in product(range(1,period,step),range(0,period,step))
            if all(label(h,r,i)%p for i in indices)}

assert phases(28,4,29,range(28))=={(1,0)}
assert lcm(60,28)==420
assert min(b for b in range(56,425) if b%420==4)==424
pairs=phases(348,12,59,range(58))
assert len(pairs)==14
indices=[70,90,214,168,260,144,297,166,222,81,25,55,167]
assert max(indices)==297
survivors=pairs & phases(348,12,349,indices)
assert survivors=={(1,0)}
print('Pairs modulo 348 after testing 59:',len(pairs),'after 349:',sorted(survivors))
assert {(-pow(2,i,59))%59 for i in range(58)}==set(range(1,59))
assert (2**11+961)%59==0 and pow(2,58,59)==1
assert [e for e in range(58) if (2**e+1)%59==0]==[29]
assert 29%3==2
print('Required divisor 29 is forbidden')
