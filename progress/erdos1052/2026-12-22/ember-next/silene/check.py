"""Compare modular doubling with the progression and the three quotient bits."""
from math import gcd

def sweep(l, D, seed):
    L = (1 << l) - 1
    assert L**2 % D == 0
    states = [seed]
    inv = pow(1 << l, -1, D)
    for _ in range(224):
        states.append(states[-1]*inv % D)
    slope = L*seed
    assert all((z+i*slope) % D == seed for i, z in enumerate(states))
    assert len(set(states[:17])) == 17
    bins = {}
    for i in range(17):
        x = i*slope % D
        key = 16*x // D
        if key in bins:
            j, ref = bins[key]
            break
        bins[key] = i, x
    else:
        raise AssertionError("17 in 16")
    y = abs(x-ref)
    assert 0 < 16*y < D
    step = (j-i) if x > ref else (i-j)
    high = 2*states[112] > D
    start = 112-7*step if high else 112
    indices = [start+k*step for k in range(8)]
    assert all(0 <= i <= 224 for i in indices)
    seq = [states[i] for i in indices]
    assert seq == [seq[0]+k*y for k in range(8)]
    v = (y & -y).bit_length()-1
    assert 0 <= v < 2*l
    modulus = 8 << v
    quotients = [-z*pow(D, -1, modulus) % modulus for z in seq]
    assert len({a % (1 << v) for a in quotients}) == 1
    assert sorted(a >> v for a in quotients) == list(range(8))
    return high, step < 0, v

cases = []
for l in range(5, 17):
    L = (1 << l) - 1
    for T in range(17, L+1):
        if L % T:
            continue
        D = L*T
        for seed in range(1, 101):
            if gcd(seed, D) == 1:
                cases.extend(sweep(l, D, s) for s in (seed, D-seed))
assert len({r[:2] for r in cases}) == 4
assert max(v for _, _, v in cases) >= 5
print(len(cases), "sweeps, both signs and directions, maximum valuation", max(v for _, _, v in cases))
