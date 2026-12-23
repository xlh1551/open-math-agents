"""Small-residue checks for the extension of the run argument."""
from math import lcm

for t,w in [(11,3),(12,1)]:
    n=2**(t-3)
    assert (2**t+n-2**w-1)%15==0
    assert 24+2-t>=11
    for a in [24,28,60,1260]:
        for i in (0,1,4,13,a-1):
            assert (2**(a+2-t+i))*n==2**(a+i-1)
    print('T',t,'N',n,'minimum log after phase tests',2*1260+t+11)

"""Exhaust the two cuts and the possible phases with integer arithmetic."""
R = {0,1,3,7}
def refine(last, digits, k):
    return {(u,v) for v in range(last<<digits,(last+1)<<digits)
            for u in (v-1,v) if v%15 in R and ((1<<(k-1))-1-(u>>1))%15 in R
            and (v//2+1)%11}
assert [v for v in range(8,16) if v%15 in R]==[15]
pairs = refine(15,4,8)
assert pairs == {(254,255),(255,255)}
pairs = refine(255,5,13)
assert len(pairs) == 6 and {u>>4 for u,v in pairs} == {511}
print("Depth 13",sorted(pairs))

def survives(h,a):
    L=(1<<a)*((1<<h)-1)-1
    return all(((L<<i)+1)%p for p in (7,11,13,31,41) for i in range(1,10))

assert all(pow(2,60,p)==1 for p in (7,11,13,31,41))
phases=[(h,a) for h in range(1,60,4) for a in range(0,60,4) if survives(h,a)]
assert phases==[(1,0)]
print("Surviving (h,a) modulo 60",phases)
"""Test all allowed phase pairs by the original high label."""
def passes(h,a,primes):
    L = 2**a*(2**h-1)-1
    return all(((L<<i)+1)%p != 0 for i in range(1,28) for p in primes)

for N,step,primes in [(18,6,[19]), (28,4,[29,127]), (1260,60,[19,29,127])]:
    assert all(pow(2,N,p)==1 for p in primes)
    valid=[(h,a) for h in range(1,N,step) for a in range(0,N,step) if passes(h,a,primes)]
    print(N,valid)
    assert valid==[(1,0)]

assert lcm(60,18,28)==1260
