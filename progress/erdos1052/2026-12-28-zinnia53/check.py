"""Independent arithmetic audit of the index-sixty height bound."""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent

def read(package, file, digest):
    for d in [root/package, *sorted(root.glob("20??-??-??-"+package), reverse=True)]:
        if (d/file).is_file():
            data = (d/file).read_bytes()
            assert sha256(data).hexdigest() == digest
            return data.decode()
    raise FileNotFoundError(file)

parent = "Yew53Complete"
text = {}
claims = []
for suffix in ("Bound","Tail","Price","Complete"):
    module = "Zinnia53"+suffix
    src = (here/(module+".lean")).read_text()
    assert re.findall(r"^import (\w+)",src,re.M) == [parent]
    names = re.findall(r"^theorem (\w+)",src,re.M)
    assert names and names == re.findall(r"^#print axioms (\w+)",src,re.M)
    text[suffix] = src
    claims.extend(names)
    parent = module
assert len(set(claims)) == len(claims) == 14
print("Zinnia53",len(text),"modules,",len(claims),"theorems")

thymus = read("thymus53","Thymus53Rows.lean",
    "0ec4e7d7afdb41f5c1deaf48def0d078acb6210c55a7aa2e1de7250a59cc47e9")
trifolium = read("trifolium53","Trifolium53Rows.lean",
    "eaf7ca78e25114df5b213662f883ac1744ff41d2a64195b512857bc1568d6c2d")
charges, [mask] = literal_eval(thymus.split("def tmxH50 : SliEntry := ")[1].splitlines()[0])
mandatory = literal_eval(trifolium.split("def trfKeys : List ℕ := ")[1].splitlines()[0])
optional = sorted(literal_eval(trifolium.split("def trfNext : Finset ℕ := ")[1].splitlines()[0]))
assert charges == (1,6,2,3,1)
assert len(set(mandatory)) == 10 and len(optional) == 13
assert max(mandatory)<2887<=min(optional) and max(optional)<9600
assert not set(mask).intersection(mandatory+optional)

def cost(p):
    n, c = p+1, 0
    while n%2 == 0:
        n //= 2
        c += 1
    return c

def z(q):
    return Q(q,q+1)

def ratio(X):
    return prod((z(p) for p in X),start=Q(1))

M = prod(p**a for p,a in zip((11,17,19,53,79),charges,strict=True))
assert M.bit_length() == 60 and M%3 == 1
target = Q(M,2**60)
B = (target/ratio(mandatory)).denominator
budget = 60-5-sum(map(cost,mandatory))
assert budget == 38
j = max(t for t in range(budget+1) if (t+len(mandatory))%2 == 1)
k, R = 23, 2**23
h = (B*R**(j-k)-1).bit_length()
C = (h+5)*2**k
assert (j,k,h,C) == (37,23,441,3741319168)
assert (5+k)*B*R**(j-k) <= 2**(h+5)
assert "(2^23)^(37-23) ≤ 2^441" in text["Price"]
assert text["Complete"].count("2^"+str(C)) == 2
assert "(h+5)*2^k ≤ C" in text["Bound"]
print("Remaining budget",budget,"remaining count at most",j)
print("Reduced denominator",B,"bits",B.bit_length())
print("Height above",C,"would force",k+1,"ordinary primes at least",R)

units = budget-(k+1)
r = z(9600)
upper = target*(1+Q(1,2**500))
floor = ratio(mandatory)*r**units*z(R)**(k+1)
floor *= prod(min(Q(1),z(p)/r**cost(p)) for p in optional)
assert units == 14 and floor > upper
spent = rejected = 0
minimizers = []
for m in range(len(optional)+1):
    for Y in combinations(optional,m):
        c = sum(map(cost,Y))
        if c>units:
            spent += 1
            continue
        price = ratio(mandatory)*ratio(Y)*r**(units-c)*z(R)**(k+1)
        assert price >= floor > upper
        if price == floor:
            minimizers.append(Y)
        rejected += 1
assert (spent,rejected) == (4731,3461)
assert minimizers == [(2887,3001,4027,4597,5737,8053,9157)]
print("Subsets",spent+rejected,"over budget",spent,"above upper bound",rejected)
print("Unique minimizing subset",minimizers[0],"cost",sum(map(cost,minimizers[0])))
print("Relative excess in parts per trillion, rounded down",int((floor/upper-1)*10**12))
