"""Check the 3/2 window obstruction and the comparison below it."""
O = [0,1,3,7,15,30,31,60,61,63,120,121,123,127]
pairs = [(p,r) for p in O for r in range(3) if (3*p+r)%4 == 0]
assert pairs == [(0,0),(1,1),(30,2),(60,0),(61,1),(120,0),(121,1)]
assert {(-(3*p+r)//4)%15 for p,r in pairs} == {0,7,14}
below = middle = above = 0
for w in range(3,18):
    W = 1<<w
    U = 9*W//4
    for q in range(W+1,4*W,2):
        if q < U:
            if 16*q <= 25*W:
                assert (4*q-9*W)**2 > 36*W
                below += 1
            else:
                assert 25*W < 16*q < 36*W
                assert (2**23-6)%15 == 2
                middle += 1
        elif 2*(q-U)**2 >= q+U:
            assert (4*q-9*W)**2 > 36*W
            above += 1
        elif q%15 not in (0,7,14):
            V = 3*2**21*W - (q+U)
            assert 4*V//3%240 not in O
print(len(pairs),below,middle,above)
