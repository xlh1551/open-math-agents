"""Recompute the smooth terminal lists and check the geometric tail."""
from ast import literal_eval
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use assertions")
text = Path(__file__).with_name('Lotus53Keys.lean').read_text()
paid = literal_eval(text.split('def lotPaid : List ℕ :=')[1].split('def lotFree')[0].strip())
low = literal_eval(text.split('def lotPaidOf')[1].split('if b then')[1].split('else lotPaid')[0].strip())
free = literal_eval(text.split('def lotFree : Finset ℕ :=')[1].split('def lotKeys')[0].strip())
free_low = literal_eval(text.split('def lotFreeOf')[1].split('if b then')[1].split('else lotFree')[0].strip())
extra = literal_eval(text.split('fgpOther ++')[1].split('theorem lot_cover')[0].strip())

# Imported numerical constants from Frangipani, Lilac53 and Laurel53.
other = [
  76471,78607,102607,115327,117127,136951,142357,208657,237157,241603,245071,257791,
  279751,318211,354463,392767,408271,432343,487387,494383,561373,569431,650011,702847,
  730591,739327,867577,995587]
C = {
    7:570321, 13:140641, 31:564469, 37:503911, 43:7821, 61:128938,
    67:31282, 73:7821, 103:125125, 127:1203, 151:46891, 157:571414,
    211:505862, 241:33463, 271:562563, 313:142827, 373:20796, 421:11723,
    487:31498, 541:125125, 577:503911, 607:500500, 631:10568, 823:1000,
    967:500500, 1087:1000, 1153:7821, 1213:1000, 1291:7844, 1801:188477,
    1933:1000, 2143:1000, 2311:880982, 2503:142609, 2887:31282, 3001:125125,
    3343:1000, 3391:525391, 4027:500500, 4327:1000, 4597:1000, 4621:761963,
    4663:7821, 4831:500500, 5167:500500, 5323:1000, 5503:1000, 5737:1000,
    6277:503968, 6781:50782, 6793:1000, 7207:1000, 8053:1000, 8191:500500,
    9157:500500, 9241:523926, 9343:1000, 9661:1000, 10111:1000, 10333:1000,
    11551:1000, 12007:1000, 12553:7935, 13567:1000, 13903:1000, 14173:144532,
    14407:507813, 15583:7935, 16111:1000, 16381:1000, 16411:15625, 16747:500500,
    18313:1000, 18481:47852, 18523:15625, 20023:140870, 21487:1000, 22153:125125,
    23977:1000, 24007:1000, 24547:31739, 27763:1000, 28627:1000, 28813:15625,
    32911:187563, 33493:1000, 34543:156250, 46093:125125, 49057:1000, 49927:39063,
    53503:125125, 53887:500500, 57037:500500, 73453:125125, 74623:156250, 76471:562563,
    78607:1000, 80263:1000, 92383:1000, 102607:500500, 107773:1000, 113383:156250,
    114073:1000, 115327:507813, 117127:1000, 131071:62500, 136951:531250, 142357:3907,
    147583:1000, 152941:125125, 160183:126954, 165247:3907, 177223:1000, 184831:531250,
    203977:62500, 205213:1000, 208657:1000, 216991:625000, 230653:15625, 237157:1000,
    241603:125125, 245071:62500, 257791:15625, 263287:500500, 273901:62500, 276343:250000,
    279751:3907, 305413:1000, 318211:625000, 354463:1000, 368743:1000, 369661:62500,
    392767:1000, 408271:250000, 428023:1000, 432343:1000, 433981:250000, 487387:500500,
    494383:1000, 524287:500500, 526573:1000, 561373:1000, 569431:3907, 587623:1000,
    591391:531250, 596863:1000, 596983:250000, 636421:250000, 650011:500500, 702847:507813,
    730591:531250, 739327:1000, 785503:15625, 867577:62500, 907063:250000, 974773:1000,
    995587:1000, 1048573:1000, 1182781:62500, 1223527:1000, 1281463:15625, 1300021:1000,
    1405693:15625, 1461181:62500, 1597663:250000, 1606783:15625, 1932823:1000, 1994623:15625
}
discount = [7, 31, 37, 43, 67, 127, 151, 157, 211, 241, 271, 373, 577, 607, 631, 967, 1087, 1291, 1801, 2311, 2887, 3001, 3343, 4027, 4597, 4663, 5323]
S = (11,17,19,53,79)
scale = 10**6
a = {p:F(scale+t,scale) for p,t in zip(S,(28,25,25,3,3))}
def y(q):
    return F(scale*q-C.get(q,scale),scale*(q+1))
def prime(p):
    return p > 1 and all(p%j for j in range(2,isqrt(p)+1))

# Independent sweep of every integer congruent to 1 modulo 6 below 10^6.
full = set()
selected = set()
bare = set()
for q in range(7,scale,6):
    x = q+1
    while x%2 == 0:
        x //= 2
    if x == 1:
        if prime(q):
            bare.add(q)
        continue
    price = y(q)
    for p in S:
        while x%p == 0:
            price *= a[p]
            x //= p
    if x == 1 and prime(q):
        full.add(q)
        if price < 1:
            selected.add(q)
assert selected == set(paid) and len(paid) == len(selected) == 36
assert full-selected == set(other+extra) and len(other+extra)==35
for q in full-selected:
    assert y(q)*prod(a[p] for p in S if (q+1)%p==0) >= 1
assert F(scale,scale+2)*min(a.values()) >= 1
assert free == {7,31,127,8191} and free_low == free-{31}
assert [q for q in paid if (q+1)%11 or q in (43,373)] == low and len(low)==29
assert not (set(paid) & free)
assert bare == free | {131071,524287}
assert set(discount) <= selected | free
assert len(set(discount))==27 and len(set(discount) & (set(low)|free_low))==20
print(len(full),"paid primes,",len(paid),"selected,",len(full-selected),"other")
print("Available terminals",len(low)+len(free_low),"low,",len(paid)+len(free),"high")

# The first omitted odd exponent is 31. Bound the entire progression.
assert {2**j-1 for j in range(3,30,2) if prime(2**j-1)} == bare
loss = F(2,2**31)/(1-F(1,4))
assert loss == F(1,805306368)
tail = y(131071)*y(524287)*(1-loss)
assert 0 < tail < 1
print("Tail loss",loss,"and full tail factor",tail)
