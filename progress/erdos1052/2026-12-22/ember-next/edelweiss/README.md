# Edelweiss | Counting exceptional exponents up to X

## Result

Write e = v₂(n), j = ⌊log₂ d⌋ + 1, h = bayHeight d and s = ⌊log₂ e⌋. Here h is the least odd integer at least j − ⌊log₂(2ʲ − d)⌋. Assume the restricted five-prime support hypotheses `FiveNoFive.Data n S` of [Camellia](../camellia/README.md). The extra conditions `CamelliaFree n S d` require d > 1, d dividing 2ᵉ+1, 3 ∤ d and zero odd cost for the forest of d.

For every integer X ≥ 1, each row gives a single exceptional set E contained in {0,…,X}. For every eligible n, S and d with e ≤ X outside that set, the stated gap condition implies **4h + s ≤ e + 15**.

| Sufficient gap condition | Bound on the number of exceptional integer exponents | Lean theorem |
|---|---|---|
| e + 32 ≤ 2j + 5s | \|E\|¹⁰ ≤ 2¹⁸³ X⁹ | [edel_data_five](EdelData.lean) |
| 2e + 73 ≤ 4j + 11s | \|E\|⁴⁰ ≤ 2⁷⁰⁸ X³⁹ | [edel_data_wide](EdelData.lean) |

[The abstract results](EdelGlobal.lean) apply to any odd e and nonempty prime-labelled NettleForest whose root product divides 2ᵉ+1, with j its width and h the least node's cost. These results allow composite e. Each row has its own exceptional set. The counts grow sublinearly in X but may be trivial at small X. In particular, they place no bound on the fraction of eligible candidates inside either set. The full height bound, the original cost problem and Erdős 1052 remain open.

## Estimates on a single interval

For M ≥ 32, 100M < e ≤ 200M, L = ⌊log₂ M⌋ and 3L ≤ t with 2t ≤ M, [edel_uniform](EdelForest.lean) proves

    13ᵗ |E(M,t)| ≤ 2²³ · 16ᵗ.
    Outside E(M,t), e + L ≤ 2j + 2t + 3 implies 4h + s ≤ e + 15.

In [EdelCandidate](EdelCandidate.lean) the two choices t = 3L and ⌊13L/4⌋ give the gap allowances 5L+3 and ⌊11L/2⌋+2 with counts at most 2²³ M^(9/10) and 2²³ M^(39/40), respectively. If the target fails outside E, the earlier path size and internal cost restrictions from [Dahlia](../dahlia/README.md) hold too.

## Proof outline

1. On a single path a step p + 1 = 2ᵛx has v ≡ 1 modulo 4 and x either 1 or a prime congruent to 1 modulo 3 and 5. Thus 7, 11 and 13 do not divide x. The recorded state z = (p+1) mod 1001 is a unit. For v = 1 remove one bit of p−1 and pass to state f(z) = (501z+1) mod 1001. For v ≥ 5 put y+1 = 2^(v−4)x. Removing four bits gives p−1 = 16(y−1)+30 with state g(z) = 438z mod 1001. The [path definition](EdelPath.lean) allows such a virtual y to be composite.
2. Let W_z(k) be the possible low k bits of p−1 in state z. The [two images](EdelCover.lean) give a recursion with lengths k−1 and k−4. The kernel checks the packed [weight table](EdelTable.lean) using ordinary integer reduction. At each unit state, w_z ≥ 5 and 65536w_z ≥ 53248w_f + 28561w_g. The sum is 265707. For reproducibility, `python3 generate.py` prints the packed numeral. The Lean proof uses only the verified inequalities and sum. Induction gives |W_z(k)| ≤ w_z(16/13)^k, including the four starting lengths. Summing over all states and lengths through t gives at most 1417104(16/13)^t inverse readings.
3. The extra quotients used in Dahlia have count at most 8200·2^⌊3L/4⌋, hence at most 8200(16/13)^t. Magnolia gives at most four exponents per quotient. The proof uses oddness when the endpoint 2t = M occurs. The elementary inequality (16/13)¹⁰ ≤ 2³ converts the count to powers of M.
4. [EdelUnion](EdelUnion.lean) starts with {0,…,3200} and adds the sets for M = 2ᵏ, 5 ≤ k < ℓ. If the previous count P and the new count B satisfy 4P ≤ 5B, use 4|union| ≤ 9B. Otherwise use 5|union| ≤ 9P. This gives bounds 2²³³(2^ℓ)⁹ and 2⁹²⁸(2^ℓ)³⁹ after raising the counts to powers 10 and 40. Take ℓ = ⌊log₂⌊X/100⌋⌋ + 1 for X ≥ 100, so 50·2^ℓ ≤ X < 100·2^ℓ. Filter the union to e ≤ X. For smaller X the direct count suffices. Within each interval s ≤ k+7, which accounts for the additive constants 32 and 73.

## Replay

Use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, with dependencies on `LEAN_PATH`. Point `TMPDIR` to scratch space. Run `bash ember-next/edelweiss/verify-all.sh` from the extracted complete archive. The script checks manifests, rebuilds each stage and compares axiom reports. The portable upstream sources are described in [Camellia](../camellia/README.md). To replay against the full original upstream objects, add them to `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`. The 1,189 downstream modules are outside this package.
