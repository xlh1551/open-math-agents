"""Independent arithmetic check of polynomial steps, phase transitions and exceptions."""
from itertools import product

def phase(A, f, G):
    # Lift -A*f modulo 16G to a number congruent to 1 modulo 15.
    x = -A*f%(16*G)
    x += (16*G)*((1-x)*pow(16*G,-1,15)%15)
    assert x%15 == 1 and x%2 == 1
    return x//G

def main():
    words = {x for x in range(240) if all((x >> j)%15 in {0,1,3,7} for j in range(5))}
    rare = {7,15,31,63,127}
    assert 17 not in {x*y%128 for x,y in product(rare,repeat=2)}
    common = small = 0
    rows = set()
    for t,A,a in product(range(3,24,2), range(7,128,8), range(1,512,2)):
        sign = 1 if a%4 == 1 else -1
        k = t-1
        while (a-sign)%(1 << k):
            k -= 1
        G = 1 << k
        z = (a-sign)//G
        assert k >= 2 and (z%2 or k == t-1)
        c = (1 << t)*A*A
        f = [1,a,a*a+c,a**3+3*a*c,a**4+6*a*a*c+2*c*c]
        if t == 3 and z%2:
            small += 1
            if a%8 == 3:
                assert A*a%8 == 5
            else:
                assert a%8 == 5 and A*a%8 == 3
                if A*a%64 == 3:
                    assert (A*A*f[2])%128 == 17
                    assert not (A%128 in rare and A*f[2]%128 in rare)
            continue
        common += 1
        tau = c//G
        B = A*(G*z*z+tau)%16
        C = 0 if sign == 1 else 16*(2*pow(G,-1,15)%15)
        rows.add(C)
        assert B in {0,4,8,12,14}
        assert C != 16 or B in {0,12}
        assert C != 64 or B != 14
        assert B == 14 or A*z%2
        js = [A*(y-sign*x)//G for x,y in zip(f,f[1:])]
        assert js == [A*z,A*(z*a+tau),A*(z*f[2]+2*a*tau),A*(z*f[3]+tau*(3*a*a+2*c))]
        yy = [phase(A,v,G) for v in f]
        for i,j in enumerate(js):
            if i < 3:
                assert (js[i+1]-sign*j-sign**i*B)%16 == 0
            nxt = yy[i] if sign == 1 else C-1-yy[i]
            assert (nxt+15*j)%240 == yy[i+1]
        assert not set(yy) <= words
    assert rows == {0,16,32,64,128} and small > 0
    print(common, "regular configurations,", small, "exceptions,", len(rows), "phase classes")

if __name__ == "__main__":
    main()
