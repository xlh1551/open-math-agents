"""Check every small odd inverse via modular inversion and direct parsing."""
survivors = []
peak = tested = 0
for x in range(8101):
    Q = 1+8*x
    z = (pow(Q, -1, 1 << 99)-1)//8
    for i in range(1, 25):
        if z & 1:
            if z & 15 != 15:
                peak = max(peak, i)
                break
            z >>= 4
        else:
            z >>= 1
    else:
        survivors.append(Q)
    tested += 1
print(tested, "inverses, max rejecting step", peak, "survivors", survivors)
pairs = [(17,8,15,17), (257,16,255,257), (273,12,15,7), (4097,24,4095,17),
         (4161,18,63,19), (4369,16,15,17), (4641,24,3615,7), (4681,15,7,31)]
assert survivors == [1]+[a for a,_,_,_ in pairs]
for Q, l, F, p in pairs:
    assert Q*F+1 == 1 << l and Q%p == 0 and F%p
    assert all(p%i for i in range(2,p)) and l*p <= 4112
    d = pow(Q,-1,1 << (l*p))
    assert any((((d-1) >> i)+1)%p == 0 for i in range(l*p+1))
assert max(l*p for _,l,_,p in pairs) == 4112
cases = 0
for s in range(19, 46):
    for u in range(s+1+(s%2), s+44, 2):
        B = 1 << u
        v = (u-1)//2
        w = v+2
        for r in range(-180,181):
            C = 1+2*r*r
            total = 1+2*((1 << v)-r)**2
            assert 9*B <= 16*total and total < 2*B
            assert (total-C)%(1 << w) == 0
            cases += 1
print(cases, "signed quotient tests")
