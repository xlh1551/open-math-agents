# How a second leaf limits the least terminal exponent

The entry point is `nettle_multiple_height` in NettleHeight.lean.
Let a nonempty finite forest have distinct integer labels p > 1 congruent to 1 modulo 3.
Each node has a positive integer cost v and satisfies

    p + 1 = 2^v · product of the child labels.

Every child belongs to the forest and has only one parent. The displayed relation already forces strict decrease along edges. Write c for total cost and d for the product of root labels. Let h be the cost of the least label m. Then m is a leaf and m+1 = 2^h.

If the forest has another leaf, d is a proper divisor of 2^e+1 and e < 2c, then

    13h < 3e + 40.

The theorem allows arbitrary natural indices e and composite labels. It describes the upper side in terms of the width c. It uses no fixed cost, Birch exclusion or largeness cutoff.

## Proof guide

1. NettleRatio, Weight and Interval derive 2^(c−h) ≤ D < 2^(c−h+2) for D = 2^c−d and show 2^c < 2d. The sum of weights 1/(p+1) is at most 7/3 times the sum over leaves. Distinct leaves have distinct odd exponents, so the latter has a geometric upper bound.
2. Write e = a+c and f = (2^e+1)/d. With B = 2^(c−a), the Acacia identities give q such that d+Bf = 2·2^c+q and D²+B = dq. In particular q·2^(2h) < 2^(c+6).
3. NettleSigned and Tree replace two leaves by −1 modulo 2^h at cost one each. Their combined original cost is at least 2h+2. This gives an integer Z congruent to d with |Z| < q. Consequently 2^min(c−a,h) < 2q.
4. For B < 2q, NettlePair proves 2^h < 4q². Otherwise the congruence for Z²+B = Zq lifts to exact equality. Uniqueness of the odd solution modulo 2^c contradicts 0 < Z < q ≤ d < 2^c. This case gives 9h < 2e+28.
5. In the remaining case 3h < c+7. Put δ = f−2^a. NettleDelta proves 0 < δ and δ·2^h < 2^(a+3). For 3a < e and t = min(e,4a), the positive multiple 2^(e−t)δ⁴ + 2^(4a−t) of f yields t+4h < e+3a+13. NettleMulti combines the inequalities.
6. NettlePath and Height supply the separate path reduction and logarithmic conversions used by Oleander. In the path case the logarithmic conclusion in this stage takes e ≤ 8q as a hypothesis.

The local forest formulation is independent of the full original integer problem. Applying it to a candidate requires establishing its forest data and the indicated divisibility and width. This estimate alone leaves the original cost problem open.

## Reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put Lean on PATH, the built Mathlib and its packages on LEAN_PATH, and select scratch space with TMPDIR. From the root of the combined archive run

```bash
bash ember-next/nettle/verify-all.sh
```

The script checks each required manifest, compiles in a fresh directory and compares every axiom report with the archived copy. The permitted axioms are propext, Classical.choice and Quot.sound. The local audit.py also checks declaration coverage and rejects placeholders.
