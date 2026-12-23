"""Test all allowed phase pairs by the original high label."""
def passes(h,a,primes):
    L = 2**a*(2**h-1)-1
    return all(((L<<i)+1)%p != 0 for i in range(1,28) for p in primes)

for N,step,primes in [(18,6,[19]), (28,4,[29,127]), (1260,60,[19,29,127])]:
    assert all(pow(2,N,p)==1 for p in primes)
    valid=[(h,a) for h in range(1,N,step) for a in range(0,N,step) if passes(h,a,primes)]
    print(N,valid)
    assert valid==[(1,0)]
