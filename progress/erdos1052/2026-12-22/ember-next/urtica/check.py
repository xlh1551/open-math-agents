"""Enumerate the four-bit alternative with the complement of U."""
R = {0,1,3,7}
possible = []
for X in range(513):
    if not all((X>>i)%15 in R for i in (6,5,1)): continue
    if ((X>>4)+1)%31==0 or (X+1)%7==0: continue
    assert X//32 <= 7 or X==511
    for Z in (X,X-1):
        if 0<=Z<512 and (-(Z//32))%15 in R:
            assert Z//32==0 or Z//2==255
            possible.append((X,Z))
print("Surviving X and Z pairs",len(possible))
assert {z//32 for x,z in possible}=={0,15}
assert all(z//2==255 for x,z in possible if z//32==15)
for b in range(4,60,4):
    div=[(p,i) for p in (11,13) for i in range(1,9) if ((2**b-1)*2**i+1)%p==0]
    assert div
    print(b,div[0])
