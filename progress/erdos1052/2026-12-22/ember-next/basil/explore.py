"""Exploratory only. Check the proposed next range, outside the Basil certificate."""
from math import isqrt
from collections import Counter

if not __debug__:
    raise SystemExit("Enable assertions")

mersenne = dict([
    (41681,1052945423),(50093,3606697),(52181,3235223),(57221,5836543),
    (57653,105504991),(59021,2102918231),(70481,5497519),(71993,6796139201),
    (73613,178437913),(80273,92474497),(81101,46714177),(81281,5940503167),
    (82421,4523923849),(98213,32017439),(98801,212422151),(99233,41079088079),
    (104381,70770319),(115013,6190229687),(123941,24306317393)])
seed = dict([
    (58733,6910730297),(77573,6826403),(85733,50187951851),(88661,44965185971),
    (62273,219256122131),(106721,174017),(117281,514523),(119981,446441)])
chain = {53813:[174763,43691],71741:[1753,877,439,5],105953:[4506937,71]}

limit = 2_000_000
flags = bytearray([1])*(limit+1)
flags[:2] = bytes(2)
for p in range(2,isqrt(limit)+1):
    if flags[p]:
        flags[p*p::p] = bytes((limit-p*p)//p+1)
primes = [p for p in range(2,limit+1) if flags[p]]


def prime(n):
    return n >= 2 and all(n%i for i in range(2,isqrt(n)+1))


def quick(h):
    e = 4*h-1
    if not flags[h]:
        return "height", next(p for p in primes if h%p == 0)
    if e%7 == 0:
        return "seven", 7
    for p in primes:
        if p*p>e:
            break
        if e%p == 0 and p%3 == 2:
            return "index", p
    for p in primes:
        r = pow(2,h,p)
        for j,x in enumerate((r-1,2*r-3,4*r-7)):
            if x%p == 0:
                return "label"+str(j),p
    return "",0


def explore():
    for h in range(32769,131073):
        if h%60 in (41,53):
            tag,p = quick(h)
            yield h,tag,p


def verify(h,tag,p):
    e=4*h-1
    assert p < 2**38 and p >= 2
    if tag == "height":
        assert p<h and h%p == 0
    elif tag == "seven":
        assert p == 7 and e%7 == 0
    elif tag == "index":
        assert p%3 == 2 and e%p == 0
    else:
        assert tag in ("label0","label1","label2")
        i = int(tag[-1])
        value = (1<<(h+i))-(2**(i+1)-1)
        assert p<value and value%p == 0


def main():
    heights = [h for h in range(32769,131073) if h%60 in (41,53)]
    assert len(heights) == 3276 and sum(flags[h] for h in heights) == 1113
    rows = list(explore())
    assert [h for h,tag,p in rows] == heights
    total = Counter(tag for h,tag,p in rows)
    print("First pass",total,flush=True)
    pending = []
    for h,tag,p in rows:
        if tag:
            verify(h,tag,p)
        else:
            pending.append(h)
    assert len(pending) == 38
    for h,p in mersenne.items():
        verify(h,"label0",p)
        pending.remove(h)
    for h,p in seed.items():
        assert p%3 == 2 and 1<p<2**38 and pow(2,4*h-1,p) == p-1
        pending.remove(h)
    print("After the 27 additional divisors",pending)
    for h,labels in chain.items():
        assert all(prime(p) and p != 2 for p in labels)
        assert pow(2,4*h-1,labels[0]) == labels[0]-1
        assert all((a+1)%b == 0 for a,b in zip(labels,labels[1:]))
        assert labels[-1]%3 == 2
        pending.remove(h)
    assert pending == [48221,64601,67421,67901,87221,109073,110261,116381]
    assert all(prime(4*h-1) for h in pending)
    print("After three proposed chains (arithmetic only)",pending)
    for h,p in ((67421,3747097),(48221,6362371),(116381,8873933),(67901,15259547)):
        verify(h,"label2",p)
        pending.remove(h)
    verify(105953,"label1",81299807)
    for h,p in ((64601,4658579),(110261,5834291)):
        verify(h,"label1",p)
        pending.remove(h)
    print("After six larger label divisors",pending)
    h = 109073
    p,q = 353647013617,176823506809
    assert prime(p) and prime(q) and (p+1)%q == 0 and (q+1)%5 == 0
    assert pow(2,4*h-1,p) == p-1
    pending.remove(h)
    assert pending == [87221]
    print("After the fourth proposed chain (arithmetic only)",pending)


if __name__ == "__main__":
    main()
