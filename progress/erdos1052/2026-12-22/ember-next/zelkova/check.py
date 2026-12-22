"""Independent arithmetic checks of the determinant and divisor argument."""
from itertools import combinations
from math import prod

def check(rows, E, D, w, A, r):
    K = w + A + 4
    s = (E + D * rows[0][0]).bit_length() - 1
    a = (D & -D).bit_length() - 1
    assert a <= A and r <= A
    fixed, sample, seen = set(), set(), set()
    for i,k,q in rows:
        e = E+D*i
        assert 0 <= i < 2**w and e % 2 and e.bit_length() == s+1
        assert 0 < k < 2**(r+1) and k%4 == 2
        assert 0 < q < min(2**(s+A-r),2**(s+r)) and q%2
        fixed.add(q+e*k)
        sample.add((pow(q,-1,2**(s+r))-1) % 2**K)
        seen.add(k)
    assert len(fixed) == len(sample) == 1 and len(seen) == len(rows)
    tested = 0
    for (i,x,p),(j,y,q),(l,z,t) in combinations(rows,3):
        det = (y-x)*(l*z-i*x)-(z-x)*(j*y-i*x)
        assert (y-x)%2**a == (z-x)%2**a == 0
        assert (D*det)%2**(K+a) == det%2**K == 0
        assert (E+D*i)*det == (p-q)*(l-i)*z-(p-t)*(j-i)*y
        assert abs(det) <= 2**(w+A+2) and det == 0
        tested += 1
    for (i,x,_),(j,y,_) in combinations(rows,2):
        M = x*y*abs(j-i)
        assert 0 < M < 2**(w+2*A+2) and all(M%k == 0 for k in seen)
    return tested

groups = total = triples = 0
for w in range(6,20):
    A = 5*w//2
    K = w + A + 4
    for length in range(2,8):
        C = prod([3,5,7,11,13,17,19][:length])
        r = C.bit_length()
        if r > A:
            continue
        for shift in (3,9,15,35,105,315,1001):
            for a in range(5):
                top = (2**shift.bit_length()-shift+2**a-1)//2**a
                offsets = [i for i in range(1,min(top,2**w)) if C%(shift+2**a*i) == 0]
                if len(offsets) < 3:
                    continue
                odd = 2**(2*K+20)+1
                D = 2**a*odd
                E = shift*odd+2**K
                coeff = [(i,2*(C//(shift+2**a*i))) for i in offsets]
                rows = [(i,k,1+(2*C-k)*2**K) for i,k in coeff]
                triples += check(rows,E,D,w,A,r)
                groups += 1
                total += len(rows)
assert groups > 0 and triples > 0
print("Synthetic groups, positions, triples",groups,total,triples)

# All low-bit coincidences in small boxes, including even steps.
hits = pairs = 0
for w in range(2,7):
    A = w+2
    K = w+A+4
    for D in range(1,22):
        for E in range(1,12):
            a = (D & -D).bit_length()-1
            if a > A:
                continue
            buckets = {}
            for i in range(2**w):
                e = E+D*i
                if e % 2 == 0:
                    continue
                for k in range(2,2**(A+1),4):
                    key = e*k%2**K
                    bucket = buckets.setdefault(key,[])
                    for j,y in bucket:
                        assert (k-y)%2**a == 0 and k != y
                        pairs += 1
                    for (j,y),(l,z) in combinations(bucket,2):
                        delta = (y-k)*(l*z-i*k)-(z-k)*(j*y-i*k)
                        assert delta%2**K == 0
                        hits += 1
                    bucket.append((i,k))
assert hits > 0 and pairs > 0
print("Congruent pairs and triples",pairs,hits)
