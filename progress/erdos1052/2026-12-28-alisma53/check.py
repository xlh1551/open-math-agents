"""Check the packed search against direct enumeration at each table call.
Run with python3 -B check.py /absolute/path/to/ember-next or from among
the pinned sibling releases with python3 -B check.py.
No primality assumption is made about Fermat survivors.
"""
from ast import literal_eval
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter, defaultdict
from math import gcd, prod
from pathlib import Path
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
budget = 60-5-sum(map(cost,mandatory))
assert budget == 38 and max(mandatory)<2**24

L = 58000
tilia = read("tilia53","Tilia53Rows.lean",
    "2452d079cdfe56c76987ebfdded8123d4b492d0c40dbe3c1efc379f92e1da514")
myrtle = read("myrtle53","Myrtle53Data.lean",
    "5669fe204d9608cb9eb3481480d229ab77baedf4323fdbafd88fd3a7961c2abf")
assert mask == literal_eval(tilia.split("def tlxU : List ℕ := ")[1].splitlines()[0])
universe = literal_eval(myrtle.split("def myxUniverse : List MyxRow := ")[1].split("\ndef ")[0].strip())
filtered = {}
for p,c,kids in universe:
    if p not in mask and set(kids)<=filtered.keys():
        filtered[p] = (c,sorted(kids))

# Independently recover the catalogue by a prime sieve and trial division.
def factors(x):
    d = 2
    while d*d<=x:
        while x%d == 0:
            yield d
            x //= d
        d += 1
    if x>1:
        yield x

primes = set(range(2,L))
for q in range(2,242):
    if q in primes:
        primes.difference_update(range(q*q,L,q))
actual = {}
labels = {2,11,17,19,53,79}
for p in sorted(primes-set(mask)-labels):
    if p%6 != 1:
        continue
    kids = [q for q in factors(p+1) if q not in labels]
    if set(kids)<=actual.keys() and len(set(kids))==len(kids):
        actual[p] = (cost(p),kids)
assert filtered == actual
assert list(filtered)[:10] == mandatory
rows = [(p,c,set(children)) for p,(c,children) in filtered.items() if p not in mandatory]
assert len(rows) == 46
assert [p for p,c,kids in rows if p<9600] == optional
print("Myrtle rows",len(universe),"filtered",len(filtered),"optional",len(rows))

# Exact suffix minima and integer lower bounds are computed separately.
scale = 2**62
old = z(2**28)**11
values = [[z(L)**e for e in range(51)]]
lower = [[int(scale*old*t) for t in values[0]]]
for p,c,kids in reversed(rows):
    last, prev = values[-1], lower[-1]
    values.append(last[:c]+[min(last[e],z(p)*last[e-c]) for e in range(c,51)])
    lower.append(prev[:c]+[min(prev[e],p*prev[e-c]//(p+1)) for e in range(c,51)])
values.reverse()
lower.reverse()
assert all(Q(a,scale)<=b for A,B0 in zip(lower,values) for a,b in zip(A,B0))
print("Lower bounds checked",len(values)*51)

delta=1+Q(1,2**500)
K=19
stats=Counter()
depths=Counter()
tops=Counter()
sieve = [
    5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,67,71,73,79,83,89,97,101,
    103,107,109,113,127,131,137,139,151,167,173,179,197,199,211,223,227,
    229,241,263,269,277,283,311,317,331,353,409,421,449,457,487,499,523,
    563,569,593,607,613,641,659,691,709,751,877,883,929,941,977,1033,1049,
    1123,1151,1201,1303,1327,1423,1427,1543,1607,1747,1933,2137,2591,2633,
    2741,2749,3011,3539,4217,4261,4547,4643,4657,5689,10589,16657]
assert len(sieve)==100 and min(sieve)>1 and max(sieve)<L

sieve_product=prod(sieve)
candidates=set()
def products(free,top):
    support=sorted((11,17,19,53,79,*free))
    W=[]
    def visit_product(value,start):
        W.append(value)
        for idx in range(start,len(support)):
            s=support[idx]
            if value*s>top: break
            visit_product(value*s,idx if s in (11,17,19,53,79) else idx+1)
    visit_product(1,0)
    assert len(W)==len(set(W))
    return W

cross_check = True
tables = []
for size, bits, count, longest in ((23,35,17414,56), (6,44,13728,39)):
    base = set(list(filtered)[:size])
    assert min(base)>79 and base<=set(mandatory+optional)
    buckets = defaultdict(list)
    for z0 in products(base, 2**bits):
        buckets[z0%1536].append(z0)
    for bucket in buckets.values():
        bucket.sort()
    assert len(buckets)==512 and sum(map(len,buckets.values()))==count
    assert max(map(len,buckets.values()))==longest
    encoded = {}
    sizes = [0]*4
    visits = [0]*4
    for residue, row in buckets.items():
        assert 0 <= residue < 1536 and residue%6 in (1,5)
        assert all(0 < v < 2**45 for v in row) and len(row)<=56
        packed = sum(v << (45*i) for i,v in enumerate(row))
        encoded[residue] = packed
        for entry in row:
            word = packed
            sizes[residue//384] += 1
            for _ in range(56):
                assert word
                word, v = divmod(word,2**45)
                visits[residue//384] += 1
                if v==entry: break
                assert v<entry
            else:
                raise AssertionError("packed membership failed")
    assert sum(sizes)==count
    assert sizes == ([4222,4356,4437,4399] if bits==35 else [3435,3431,3445,3417])
    assert visits == ([74839,79223,81823,80938] if bits==35 else [49158,49058,49421,48540])
    print("Quarter products",sizes,"digits examined",visits)
    tables.append((bits,base,encoded))
    print("Table",size,"ordinary bases, cap 2^"+str(bits),count,"entries, longest list",longest)

def shifts(free,top,lo,j,h,k,i,a,x):
    d = 2**i
    if h>k+1:
        result = products(free, top//d)
        stats["direct"] += len(result)
        return result

    assert 1<=i<=j-h+1 and k<=h
    bits,base,buckets = next(row for row in tables if top//d<=2**row[0])
    stats["tier "+str(bits)] += 1
    available = sorted(free-base)
    unavailable = prod(base-free)
    # Each pair c,b represents c*w = b modulo 1536.
    required = []
    if i==1:
        required.append((1,1))
    if h==k+1:
        b = 2**(j-i-(h-1))*x
        c = d*b + (1536 - a%1536)
        assert c%3==a%3!=0 and c%2==1
        required.append((c,b))

    result = []
    def outer(v,start):
        stats["outer"] += 1
        seen = set()
        for c,b in required:
            # Proposed inverse and explicit check as in ald_bucket.
            inv = pow((c*v)%1536,127,1536)
            assert inv*(c*v)%1536==1
            residue = inv*b%1536
            if residue in seen:
                stats["duplicate lookups skipped"] += 1
                continue
            seen.add(residue)
            stats["lookups"] += 1
            assert (residue in buckets)==(residue%6 in (1,5))
            word = buckets.get(residue,0)
            for _ in range(56):
                if word==0: break
                word, z0 = divmod(word,2**45)
                stats["inspected"] += 1
                shift = d*v*z0
                if shift>top:
                    break
                if shift<=lo:
                    continue
                stats["in range"] += 1
                assert (gcd(z0,unavailable)==1)==all(z0%q for q in base-free)
                if gcd(z0,unavailable)==1:
                    result.append(v*z0)
        for index in range(start,len(available)):
            u = v*available[index]
            if d*u>top:
                break
            outer(u,index+1)
    outer(1,0)
    assert len(result)==len(set(result))
    if cross_check:
        # This comparison does not use the modular inverse or the tables.
        # It applies the actual child tests to every generated odd product.
        def passes(w):
            p = d*w-1
            if p<lo or p%6!=1:
                return False
            nk = max(0,k-int(p>2**24 and p%3072==1))
            if nk>h-1:
                return False
            if (a*w*2**(60+h-1-j+i)-x*p*2**60)%3:
                return False
            return nk!=h-1 or (a*w-2**(j-i-h+1)*x*p)%1536==0
        full = products(free,top//d)
        stats["cross-check products"] += len(full)
        assert set(filter(passes,result))==set(filter(passes,full))
    return result

def search(free,r,h,j,k,a,x,low=L,path=()):
    # h is the actual remaining count, k a lower bound for the number of roots.
    g=h-k
    assert r==Q(2**60*x,a*2**(55-j))
    assert all(79 < q < low for q in free)
    assert 0<=k<=h<=j<=55
    if (a*2**(60+h-j)-x*2**60)%3:
        stats['mod 3 cuts']+=1
        return
    # The unreduced denominator y is updated exactly by y <- y*(p+1).
    # At a leaf y = 2^(55-j) * a/M, and the child increases 55-j by i.
    assert a%M==0
    assert a%2==1 and x%2==1 and x%3==1
    if h==k and (a-2**(j-h)*x)%1536:
        stats['all-root cuts']+=1
        return
    # A seventh step, an unresolved remaining product, or an unbounded top
    # would be a failure of this proposed certificate, never a successful cut.
    assert len(path)<6 and r>delta and h>0, (path,h,j,k)
    depths[len(path)]+=1
    lo=max(low,int(1/(r-1))+1)
    if h==k:
        lo=max(lo,2**24+1)
    top=int(h*r/(r-delta))
    v=r*z(2**24)**k
    if v>delta:
        top=min(top,int(g*v/(v-delta)))
    tops[g]=max(top,tops[g])
    if top<=lo:
        stats['empty intervals']+=1
        return
    for i in range(1,j-h+2):
        if 2**i>top: continue
        for w in shifts(free,top,lo,j,h,k,i,a,x):
            stats['products']+=1
            if i==1: stats['odd products']+=1
            p=2**i*w-1
            assert p+1<=top and cost(p)==i
            if p<lo: continue
            stats['in interval']+=1
            if p%6!=1: continue
            stats['one mod six']+=1
            nk=max(0,k-int(p>2**24 and p%3072==1))
            if nk>h-1:
                continue
            if (a*w*2**(60+h-1-(j-i))-x*p*2**60)%3:
                stats['child mod3 cuts']+=1
                continue
            # Apply the next all-root test before trial division.
            if nk==h-1 and (a*w-2**(j-i-h+1)*x*p)%1536:
                continue
            assert 16657<p
            assert (gcd(p,sieve_product)!=1)==any(1<d<p and p%d==0 for d in sieve)
            if gcd(p,sieve_product)!=1:
                candidates.add(p)
                stats['known proper divisor']+=1
                continue
            if pow(2,p-1,p)!=1:
                stats['Fermat rejections']+=1
                continue
            nf={q for q in free if (p+1)%q!=0}|{p}
            search(nf,r*z(p),h-1,j-i,nk,a*w,x*p,p+1,path+(p,))

def visit(i,e,r,free,path):
    stats['visits']+=1
    if r<=1 or r*z(2**24)**K*lower[i][e]>delta*scale:
        return
    if i<len(rows):
        p,c,kids=rows[i]
        visit(i+1,e,r,free,path)
        if c<=e and kids<=free:
            visit(i+1,e-c,r*z(p),(free-kids)|{p},path+(p,))
        return
    j=e+K
    Z=mandatory+list(path)
    x=prod(Z)
    y=prod(q+1 for q in Z)
    a=M*prod((q+1)>>cost(q) for q in Z)
    assert y*M==a*2**(55-j)
    assert r==Q(2**60*x,M*y)
    stats['leaves']+=1
    for h in range(K,j+1):
        stats['sizes']+=1
        search(free,r,h,j,K,a,x)

visit(0,budget-K,ratio(mandatory)/target,set(mandatory),())
print('Stats',dict(stats))
print('Visits after cuts by depth',dict(sorted(depths.items())))
print('Largest inclusive upper bound on the shift per h-k',dict(sorted(tops.items())))
print('Distinct sieve candidates',len(candidates))
assert (stats["visits"],stats["leaves"],stats["sizes"])==(16577,575,1375)
assert (stats["mod 3 cuts"],stats["all-root cuts"],stats["empty intervals"])==(679,298,77)
assert depths=={0:398,1:578,2:2921,3:434,4:34,5:2}
assert (stats["tier 35"], stats["tier 44"])==(4176,50)
assert (stats["outer"],stats["lookups"],stats["inspected"])==(21966,37379,79194)
assert (stats["in range"],stats["direct"],stats["products"])==(14985,100995,107275)
assert stats["known proper divisor"]==20283 and stats["Fermat rejections"]==974
assert len(candidates)==2691 and max(tops.values())==18494676418360
if cross_check:
    assert stats["cross-check products"]+stats["direct"]==5707070
    print("Direct enumeration confirmed the same surviving candidates at every table call.")
print("Exploratory search closed all trials within six levels.")
