# Poppy | Large prime factors

Astra recommends extending [Orchid](README.md) to exceptional exponents e ≤ N with a prime divisor p and small cofactor r = e/p ≤ R. Include every upper-side case and the same lower window e ≤ 2j+s+3. Keep the failure condition 4h+s > e+15. Count distinct e once, allowing any number of witnesses or factorizations.

The following targets are a proof plan. Check the latest checkpoint for the status of later stages.

    t = ⌊log₂ N⌋,  t < 4R,  R ≥ 2
    |E|^38 ≤ 2^988 R^76 N^15.

For R = ⌊N^(1/4)⌋ this gives |E|^19 ≤ 2^494 N^17. It includes all factorizations with p ≥ e^(3/4). For R = ⌊N^(3/10)⌋ the analogous bound is |E|^190 ≤ 2^4940 N^189, including p ≥ e^(7/10). Treat the small cases separately where the displayed hypotheses on R fail.

## Count the blocks at their actual lengths

Let s = ⌊log₂ e⌋ and 2m = u+G, where m = K+2 as in Orchid. Then 2m ≤ u+t−12 and u ≤ t+3. Set S_m = orchidSamples m, and use the block z from orchid_word at N = m in that lemma. Its m bits still determine q.

* 89^m |S_m| ≤ 2^15 · 117^m by 13·60·117^12 ≤ 2^15·89^12 and wattle_all_count.
* Form A_i = ⋃_{m≤i} {m} × S_m, then B_t = ⋃_{i≤t} {i} × A_i. Apply the induction in [wattle_total](../wattle/WattleRead.lean) twice, using 8·89+117 ≤ 8·117. This gives 89^t |B_t| ≤ 2^21 · 117^t.
* Take i = m+⌊(t+3−u)/2⌋. We have m ≤ i ≤ t. Because u is odd, i and m determine u for a fixed t. Record (r−1, sign, side, i, m, z), giving at most 4R|B_t| choices. This avoids a logarithmic loss from counting each block length as if it had length t.

## Bound the number of exponents sharing one tuple

Put X = 2^(⌊r/2⌋+⌊(u+3)/2⌋), C = 1 below and C = 2^u above, and T = 1+2^u+C·2^r. By jade_sign and kalmia_pos or kalmia_neg, p divides Δ = |q+X−T| or Δ = |q−(T+X)| according to the recorded sign. Prove 0 < Δ < 2^(r+s+5).

1. If r ≥ s+7 use q ≤ 2^s and u ≤ s+3 to exclude equality by size.
2. For 7 ≤ r ≤ s+6 use kalmia_match on any equality to get KalmiaExact. Apply lantana_both at scale 2s+10. The hypotheses follow from nerine_growth, the failure bound and u+r ≤ 2s+9.
3. For r = 1 use jade_prime for the lower side. Then C = 1 and equality contradicts kalmia_eight modulo 4. The remaining values of r are excluded by kalmia_factor.

The distinct prime divisors of Δ number at most r+s+5 ≤ 8R. Use Finset.pow_card_le_prod and Nat.prod_primeFactors_dvd. For a fixed tuple, q is determined by orchid_odd. Thus Δ is fixed and e ↦ p = e/r is injective. Apply Finset.card_le_mul_card_image_of_maps_to to obtain |E| ≤ 32 R² |B_t|, then raise to the 38th power and use 117^38 ≤ 2^15 · 89^38.

A separate target is widening the lower prime-square window to 2u ≤ 3s. Three distinct primes sharing the same tuple would force agreement modulo 30pPQ of two unequal integers below 30p³. This gives at most two primes per tuple.
