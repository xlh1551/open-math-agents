"""Independent phase and forbidden-shift checks."""
from itertools import product
from math import gcd
K = 17361641481138401520
count = 0
kept = []
for t in range(15,129):
    if t%4 not in (0,3):
        continue
    N = 2**(t-3)
    for E in range(1,60,6):
        if E%4 != (3 if t%4 == 3 else 1):
            continue
        count += 1
        D=(pow(2,E,143)+1)*pow(9*N,-1,143)%143
        states = {0}
        for i in range(1,67):
            M=2**i
            states = {A for a,b in product(states,range(2))
                if not (A:=(a+b*(M//2)))%min(M,8)
                and (B:=(N-pow(A+1,-1,M))%M)>=0
                and all((-v*pow(M,-1,15))%15 in (0,1,3,7) for v in (A,B))
                and gcd((M-B)*(M-1-A+D),143)==1}
            if not states:
                break
        if states:
            kept.append((t,E))
            assert {a%2**65 for a in states}=={K}
assert count==290 and kept==[(72,13),(83,19),(84,1),(92,13),(104,1),(119,7)]
assert {(1+K%2**i-2**i)%17 for i in range(66)}==set(range(17))
print(count,"phases checked, surviving phases",kept,"all excluded by 17")

# The short flank in the proof of divisibility by 13.
allowed = [y for y in range(13) if all((2**i*y+1)%13 for i in range(11))]
assert allowed == [0,11]
for t in range(52,174,60):
    f = (9*pow(2,t-3,13)-11)%13
    assert f == 7
    d = (2+1)*pow(f,-1,13)%13
    assert d == 6 and (d-1+8)%13 == 0
for t in range(15,129):
    gap = 2*t-6
    k = 4*((gap+16)//8)+1
    assert k <= t+6 and all(i%4 for i in range(k,t+6))
    for a in range(t+6,t+10):
        if a%4==0 and t%4 in (0,3):
            assert a >= t+8
print("Checked ten-zero case, allowed depths and rounding")
