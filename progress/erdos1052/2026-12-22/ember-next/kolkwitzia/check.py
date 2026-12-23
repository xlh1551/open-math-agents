"""Independent checks of the periods, dyadic probe and descent constants."""
from math import gcd, isqrt, lcm
from pathlib import Path

T = 2528760948139150268710991174144187693300
F, J = 60000000000, 65000000000
orders = []
for p in range(3, 510, 2):
    if all(p%i for i in range(2, isqrt(p)+1)):
        if len({pow(2, i, p) for i in range(p-1)}) == p-1:
            orders.append(p-1)
assert 18 in orders and 28 in orders and lcm(60,18,28) == 1260
assert lcm(*orders) == T
assert T%4 == 0 and gcd(T//4,2) == 1
assert 132910002225 - 2*J >= 2*1260 and J-F > 0
assert T > 800*F and 100*(J-1-F) > J
assert 2*1260 + 3 + 11 == 2534
for k in range(12):
    D = 2**k
    modulus = 2**D + 1
    for u in range(1,8):
        c = D*u
        P = (2**(2*D))*modulus
        Q = (pow(2,c,modulus)*(P+1)-1)%modulus
        if u%2:
            assert (pow(2,2*D-1,modulus)*Q+1)%modulus == 0
        else:
            assert Q == 0
text = Path("KolkwitziaInterval.lean").read_text()
assert str(T)+"∣r" in text and str(2*J)+"*r+2534" in text and str(F)+"*r+2" in text
print("Checked all primitive-root periods through 509, dyadic probes and descent constants")
