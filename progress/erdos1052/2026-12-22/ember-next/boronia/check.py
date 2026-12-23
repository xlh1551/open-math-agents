"""Check each transition, independently of the size of the word."""
R={0,1,3,7}
pairs=[{(0,0),(2,1),(3,3)}, {(0,0),(4,3),(7,7)},
       {(0,0),(8,7)}, {(0,0),(1,0),(1,1)}]
for s,layer in enumerate(pairs):
    children={(2*x+i,2*y+j) for x,y in layer for i in (0,1) for j in (0,1)}
    valid={(X,Y) for X,Y in children if 7*X<8*(Y+1) and 8*Y<=7*(X+1)
           and (2**((s+3)%4)-X-1)%15 in R and Y%15 in R}
    assert valid == pairs[(s+1)%4]
    print(s,sorted(valid))
    for k in (20+s,60+s,200+s):
        T=1<<(k+1-6)
        for X,Y in children:
            p=112*T+X
            n=49*T+Y
            if p*p<256*T*(n+1) and 256*T*n<(p+1)**2:
                assert 7*X<8*(Y+1) and 8*Y<=7*(X+1)
            for t,w in ((12,3),(13,1)):
                c=k+2-t
                assert ((2**c)*(2**t-2**w-1)+n)%15 == Y%15
            assert (2**(k+2)-p-1)%15 == (2**((s+3)%4)-X-1)%15
for m in range(18,2049):
    centre=49*2**(m-6)
    for x,y in pairs[m%4]:
        q=centre+y+1
        assert 16*(q-centre)**2<=q+centre
for w,T in [(1,[8,12]),(3,[3,7,11])]:
    print("Remaining gaps for e mod 4 =",w,[2*t-6 for t in T])
