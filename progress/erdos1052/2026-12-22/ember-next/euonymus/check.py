"""Check the exact square, residue obstruction and possible phases."""
P=(7,11,13,31,41)
D={0,1,3,7}
heights=[h for h in range(1,60,4) if all((2**(h+k)-x)%p
         for p in P for k,x in [(2,7),(3,15),(4,31)])]
assert heights==[1,13,37]
print('Height residues modulo 60',heights)
assert 1984**2==4096*961 and 2*1984+1<4096
assert pow(2,12,13)==1
squares={z*z%13 for z in range(13)}
rows=[]
for h in (1,5,9):
    for m in range(60,72):
        if m%4!=1 or (4*h+m+11)%6:continue
        q=961*2**(m-10)+1
        residue=(q*q+2**(m+2*h)*q-2**(m-8))%13
        assert residue not in squares
        rows.append((h,m%12,residue))
assert rows==[(1,9,5),(5,5,2),(9,1,5)]
print('Excluded (h mod 12, m mod 12, square residue)', rows)
assert [b%4 for b in range(56,60) if (2**(b+2)-31*2**(b-3)-2)%15 in D]==[0]
