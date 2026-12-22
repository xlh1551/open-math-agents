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
