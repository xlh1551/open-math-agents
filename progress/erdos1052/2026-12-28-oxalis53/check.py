"""Compare the product search with direct division and with a product-set expansion."""
from pathlib import Path
from ast import literal_eval

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
S = (11,17,19,53,79)

def products(lo,top,c,F):
    """Build powers and subsets factor by factor, without a recursive sorted scan."""
    assert F.isdisjoint(S)
    values = {(1<<i,i) for i in range(1,c+1) if (1<<i)<=top}
    for q in sorted(F,reverse=True):
        values |= {(x*q,i) for x,i in values if x*q<=top}
    for q in reversed(S):
        more = set()
        for x,i in values:
            while x*q<=top:
                x*=q
                more.add((x,i))
        values |= more
    return len(values),sorted((x,i) for x,i in values if x>lo)

def scan(lo,top,c,F):
    V = sorted([*S,*F])
    def rec(x,i,start,fuel):
        assert fuel>0
        if x>lo:
            yield (x,i)
        for a in range(start,len(V)):
            q = V[a]
            if x*q>top:
                break
            yield from rec(x*q,i,a+int(q not in S),fuel-1)
    return sorted(pair for i in range(1,c+1) if (1<<i)<=top
                  for pair in rec(1<<i,i,0,top.bit_length()))

def direct(lo,top,c,F):
    for x in range(lo+1,top+1):
        i = (x & -x).bit_length()-1
        if 1<=i<=c:
            odd = x>>i
            for q in S:
                while odd%q==0:
                    odd//=q
            for q in F:
                if odd%q==0:
                    odd//=q
            if odd==1:
                yield x,i

def main():
    source = (here/'Oxalis53Complete.lean').read_text()
    assert tuple(literal_eval(source.split(':=\n  ([')[1].split('] ++')[0]))==S
    tests=hits=0
    for F in (set(),{7,13,241},{73,373,1213,1291,1801,1933}):
        for lo,top in ((0,1),(0,4096),(241,242),(242,242),(97,98),(22000,58000)):
            for c in (0,1,2,6):
                expected = list(direct(lo,top,c,F))
                assert products(lo,top,c,F)[1]==scan(lo,top,c,F)==expected
                hits+=len(expected)
                tests+=1
    assert products(241,242,1,set())[1]==[(242,1)]
    assert not products(97,98,1,{7})[1]
    print('Intervals and budgets',tests,'shift and exponent pairs',hits)

if __name__=='__main__':
    main()
