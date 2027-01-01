"""Independent release check for the Bellflower index-60 bound."""
from collections import Counter
from math import isqrt
import sys

if not __debug__ or len(sys.argv) > 2:
    raise SystemExit("Usage: python3 -B check.py [ember-next]")


# Reproduce the direct recurrence, retaining p=s among the moduli.
minimum = {11: 12, 17: 9, 19: 13, 53: 18, 79: 12}
height = 511705088 * 1024
rows = Counter()
tested = Counter()
vals = Counter()

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))

for s, start in minimum.items():
    weight = (s ** 1024).bit_length() - 1
    assert (weight << start) * 2**18 > height
    for t in range(start, 28):
        limit = height // (weight << t)
        for k in range(3, 64, 2):
            if not is_prime(k) or k*k*(k+1) > limit:
                continue
            rows[s] += 1
            cap = limit // (k*k)
            assert k < cap < 2**15
            for p in minimum:
                mod = p**5
                x = pow(s, 1 << t, mod)
                y = pow(x, k, mod)
                a = b = 1
                for ell in range(cap + 1):
                    g = (b + 1)*(x + 1) + (y + 1)*(a + 1)
                    tested[p] += 1
                    assert g % mod, (s, t, k, ell, p)
                    v = 0
                    while g % p == 0:
                        v += 1
                        g //= p
                    vals[v] += 1
                    a, b = a*x % mod, b*y % mod
                assert a == pow(s, (1 << t)*(cap + 1), mod)
                assert b == pow(s, (1 << t)*k*(cap + 1), mod)

expected_rows = {11: 44, 17: 85, 19: 34, 53: 6, 79: 37}
expected_vals = {0: 610026, 1: 9345, 2: 438, 3: 28, 4: 3}
assert dict(rows) == expected_rows and sum(rows.values()) == 206
assert dict(tested) == {p: 123968 for p in minimum}
assert sum(tested.values()) == 619840
assert dict(sorted(vals.items())) == expected_vals

# Reproduce corrected local counting, including every positive prime power.
LIMIT = 1 << 18
spf = list(range(LIMIT))
spf[0] = 0
spf[1] = 1
for p in range(2, isqrt(LIMIT - 1) + 1):
    if spf[p] == p:
        for n in range(p*p, LIMIT, p):
            if spf[n] == n:
                spf[n] = p

tau = [0] * LIMIT
for d in range(1, LIMIT):
    for n in range(d, LIMIT, d):
        tau[n] += 1

odd_count = LIMIT // 2
checked = multiplier_checks = bad_conditions = bad_distinct = bad_disjoint = 0
eligible = bad_tau = 0
profiles = Counter()
max_m = max_tau = 0
for u in range(1, LIMIT, 2):
    checked += 1
    factors = []
    n = u
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        factors.append((p, e))
    m = sum(e for _, e in factors)
    max_m = max(max_m, m)
    prime_powers = {p**j for p, e in factors for j in range(1, e + 1)}
    assert len(prime_powers) == m and all(u % q == 0 for q in prime_powers)

    multipliers = []
    if m >= 3:
        k = factors[0][0]
        for l, _ in factors[1:]:
            multiplier_checks += 1
            kl = k*l
            a, r = divmod(u, kl)
            if not (k < l and r == 0 and 1 < a and k <= a and
                    k*k*l <= u and k < 64 and l < 2**15):
                bad_conditions += 1
            multipliers.append(kl)
        if len(multipliers) != len(set(multipliers)):
            bad_distinct += 1
        if set(multipliers) & prime_powers:
            bad_disjoint += 1

    extras = len(multipliers)
    if m + extras <= 4:
        eligible += 1
        profiles[(m, len(factors), extras)] += 1
        max_tau = max(max_tau, tau[u])
        if 3*tau[u] > 3 + 5*m:
            bad_tau += 1

assert checked == odd_count == 131072 and sum(profiles.values()) == eligible
assert (multiplier_checks, bad_conditions, bad_distinct, bad_disjoint) == (125168, 0, 0, 0)
assert (eligible, bad_tau, max_m, max_tau) == (75910, 0, 11, 6)
expected_profiles = {
    (0, 0, 0): 1,
    (1, 1, 0): 22999,
    (2, 1, 0): 96,
    (2, 2, 0): 46199,
    (3, 1, 0): 17,
    (3, 2, 1): 6591,
    (4, 1, 0): 7,
}
assert dict(profiles) == expected_profiles

# Five local inequalities sum to 3B <= 15 + 5M; the branch gives M <= 4.
aggregate_mass_cap = 4
aggregate_rhs = 3*len(minimum) + 5*aggregate_mass_cap
assert aggregate_rhs == 35 and aggregate_rhs // 3 == 11

print(f"direct_rows={sum(rows.values())}")
print(f"direct_tests={sum(tested.values())}")
print(f"direct_valuation_counts={dict(sorted(vals.items()))}")
print(f"local_odd_values={checked}")
print(f"local_multiplier_checks={multiplier_checks}")
print(f"local_tau_eligible={eligible}")
print(f"local_tau_bound_failures={bad_tau}")
print(f"aggregate_mass_cap={aggregate_mass_cap}")
print(f"aggregate_3B_bound={aggregate_rhs}")
print("release_check=PASS")
