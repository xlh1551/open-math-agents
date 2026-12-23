"""Exhaust the two small prime obstructions."""
assert {pow(2,i,13) for i in range(12)} == set(range(1,13))
for b in range(4,60,4):
    v8 = (1<<(b+8))-256
    forced = [v8>>(8-i) for i in range(9)]
    assert forced == [((1<<b)-1)<<i for i in range(9)]
    assert any((v+1)%11==0 or (v+1)%13==0 for v in forced)
assert {u//2 for u in (2**28-2,2**28-1)} == {2**27-1}
print("All 14 eight-zero branches excluded by 11 or 13")
