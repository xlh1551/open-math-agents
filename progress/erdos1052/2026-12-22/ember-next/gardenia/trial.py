"""Exploratory integer divisibility checks, not a Lean certificate.

Run with python3 -B trial.py. Outputs trial.csv and trial.hex beside this file.
Rows cover h = 8201 + 12*i for 0 <= i < 682. The lower-side argument
would need to force the primality of h, m = 2**h-1, 2*m-1 and 4*m-3
and the condition 5 does not divide 4*h-1. Those implications are not
proved by this script.

Each packed row uses 35 bits, from low to high in the table.
Low 32 bits store a divisor p. High 3 store a selector.
0,1,2 select the Mersenne label and its first two cost-one parents.
3 selects h. 4 selects 4*h-1, with p = 5.
"""
from pathlib import Path
from math import isqrt
import csv

BASE = Path(__file__).resolve().parent
H = tuple(range(8201, 16385, 12))
assert len(H) == 682
LIMIT = 5_000_000
SPECIAL = {
    8933: (0, 36_232_249),
    9413: (1, 8_428_393),
    12473: (0, 340_662_577),
    15173: (0, 2_777_963_879),
}

def trial_primes(limit):
    composite = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not composite[p]:
            composite[p*p::p] = b'\1' * ((limit-p*p)//p+1)
    return (p for p in range(3, limit+1, 2) if not composite[p])

def eligible_rows():
    rows = {}
    for h in H:
        if (4*h-1)%5 == 0:
            rows[h] = (4, 5)
            continue
        for p in range(2, isqrt(h)+1):
            if h%p == 0:
                rows[h] = (3, p)
                break
    return rows

def generate_trial():
    rows = eligible_rows()
    remaining = set(H) - rows.keys()
    assert len(remaining) == 164
    for p in trial_primes(LIMIT):
        for h in tuple(remaining):
            x = pow(2,h,p)
            for k, residue in enumerate((x-1, 2*x-3, 4*x-7)):
                if residue%p == 0:
                    rows[h] = (k,p)
                    remaining.remove(h)
                    break
    assert remaining == SPECIAL.keys()
    rows.update(SPECIAL)
    return rows

def verify(h, k, p):
    assert 0 <= k <= 4 and 1 < p < 2**32
    x = 1 << h
    v = (x-1,2*x-3,4*x-7,h,4*h-1)[k]
    assert p < v and v%p == 0, (h,k,p)
    assert k != 4 or p == 5

if __name__ == "__main__":
    rows = generate_trial()
    packed = 0
    with (BASE/"trial.csv").open("w",newline="") as out:
        writer = csv.writer(out,lineterminator="\n")
        writer.writerow(["i","h","selector","divisor"])
        for i,h in enumerate(H):
            k,p = rows[h]
            verify(h,k,p)
            writer.writerow([i,h,k,p])
            packed |= (p + (k << 32)) << (35*i)
    (BASE/"trial.hex").write_text(hex(packed)+"\n")
    saved = int((BASE/"trial.hex").read_text(),16)
    for i,h in enumerate(H):
        z = (saved >> (35*i)) % (1<<35)
        k,p = divmod(z, 1<<32)
        assert rows[h] == (k,p)
        verify(h,k,p)
    print(len(H), "rows, all proper divisors verified twice")
    print("Counts", [sum(v[0] == k for v in rows.values()) for k in range(5)])
    print("Special rows", SPECIAL)

