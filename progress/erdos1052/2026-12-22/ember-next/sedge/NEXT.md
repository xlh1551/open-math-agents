# Open directions after Sedge

These are proposals from the Astra review. Neither conclusion below is certified in this stage.

## Height for forests with prime labels

Start with odd e, a nonempty NettleForest F with prime labels and root product d dividing 2^e+1, and any divisor p ≥ 7 of e. Write j for the width, h for the cost of its least label, G = e+4−4h, u = |e−2j| and w = max(16,⌊log₂ p⌋,G+8,u). Aim for

    e ≤ 19p²w,        e < 722p⁴G.

For p ≥ 13 aim for constants 14 and 392. This would give a linear improvement in the height bound for each fixed p, independently of the five-prime classification.

Assume e > 19p²w. The resulting separation between e and G should force a single leaf by the multiple-leaf bounds used in Nerine. Now nettle_path gives prime d and nettle_interval gives 2^j < 2d, so d > 2^(e/p)+1. Use kalmia_index to bound q from q·2^(2h) < 2^((e+u)/2+6). The choice of w gives q ≤ 2^w. Use poppy_root for parity, the square and the link. Repeat the complementary-divisor argument of SedgeData, with 16 ≤ w and ⌊log₂ p⌋ ≤ w in place of the earlier bound on ⌊log₂ e⌋. Then 9k ≤ 4p, or 9k ≤ 3p for p ≥ 13.

In the remaining nontrivial range e ≥ 128 and e > 8G, Hibiscus should give u² < 2eG. The other terms in w are handled by G ≥ 3, (G+8)² ≤ 16G² and (⌊log₂ p⌋)² ≤ e. Square and cancel. Check the upper-side improvement from gardenia_wide separately.

## Counting exceptions over all widths

Return to PoppyBad and count pairs with e ≤ N. Follow the rough-integer recurrence in [Reed NEXT](../reed/NEXT.md), replacing its trial constant 3528 with the proved 392 from sedge_factor. With t = ⌊log₂ N⌋, try to prove t P(N) ≤ 512N. Quill makes projection to the exponent injective. Split at te ≤ N. For t ≥ 512 and te > N every prime factor should exceed 2^(⌊t/5⌋+1). Use the primorial estimate and double counting to bound the remaining exponents. This approach would address the range left outside Quill's width conditions.
