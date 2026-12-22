from itertools import product

words = [x for x in range(240) if all((x >> i)%15 in {0, 1, 3, 7} for i in range(5))]
assert words == [0, 1, 3, 7, 15, 30, 31, 60, 61, 63, 120, 121, 123, 127]
def check():
    hits = [0]*5
    for D in (0,1,2,4,8):
        C = 0 if D == 0 else 16*(2*pow(D,-1,15)%15)
        counts = [0]*5
        for Y, J, B in product(words, range(16), (0,4,8,12,14)):
            if (D == 2 and B not in (0,12)) or (D == 8 and B == 14) or (B != 14 and J%2 == 0):
                continue
            counts[0] += 1
            for i in range(4):
                if D:
                    Y = (C-1-Y+15*J)%240
                    J = ((-1)**i*B-J)%16
                else:
                    Y = (Y+15*J)%240
                    J = (J+B)%16
                if Y not in words:
                    break
                counts[i+1] += 1
        assert counts[-1] == 0
        print(D, C, counts)
        hits = [a+b for a,b in zip(hits,counts)]
    print("totals", hits)

def half():
    count = 0
    for w,A,j in product(range(3,28), range(7,256,8), range(6)):
        X = 1 << w
        q = (X-1)*pow(A,-1,2*X)%(2*X)+2*j*X
        a = (A*q+1)//X
        if A*a >= X:
            continue
        assert a%2 and (A*q+1)==a*X
        M = 8*X*X
        qi = pow(q,-1,M)
        d = (1+2*X*X*qi*qi)*qi%M
        assert (d*q-1-2*X*X*d*d)%M == 0
        assert (d-1)//(X*X)%8 == 2
        count += 1
    print(count, "half-precision tests")
    assert count > 0

if __name__ == "__main__":
    half()
    check()
