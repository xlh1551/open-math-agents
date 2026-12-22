"""Reconstruct the weight numeral for comparison with EdelTable.lean."""
from math import gcd
w=[5]*1001
for i in range(2594):
    v=[max(5,(53248*w[(501*z+1)%1001]+28561*w[(438*z)%1001]+65535)//65536) if gcd(z,1001)==1 else 0 for z in range(1001)]
    if v==w: break
    w=v
assert i==2593 and max(w)==1265 and sum(w)==265707 and v==w
print(hex(sum(a<<(11*z) for z,a in enumerate(w))))
