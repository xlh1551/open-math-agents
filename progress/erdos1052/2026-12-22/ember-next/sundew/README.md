# A growing width penalty on both sides of a power of two

Use the [restricted height problem](INDEX.md) and write e = v₂(n), j = bayWidth d, h = bayHeight d, u = e−2j and g = e+4−4h. Suppose e is prime, a ≥ 2 and

    e = 2ᵃ+c,     |c| ≤ 2ᴸ,     e ≥ 2^(a−1).

[SundewPrime](SundewPrime.lean) proves that **any failure** of 4h+⌊log₂ e⌋ ≤ e+15 must satisfy

    2a + ⌊log₂ a⌋ ≤ u + g + 2L + ⌊log₂(2g+3)⌋ + 67.

The offset c is a signed integer. There is no upper bound on e in the theorem. For L < a the lower bound on e is automatic. [SundewHeight](SundewHeight.lean) states the result using the distance to 2ᵃ and gives the height conclusion by contraposition.

For fixed g and L this forces u to exceed 2a by an amount tending to infinity. In the special case e+1 = 4h one gets 2a + ⌊log₂ a⌋ ≤ u + 2L + 73. This is an asymptotic improvement. The [Hyssop](../hyssop/README.md) and [Indigo](../indigo/README.md) inequalities for small offsets can be stronger at smaller a. When g itself grows, it must be retained in the estimate.

## How the offset gives a short residue

Use the [Ginger record](../ginger/GingerData.lean), so 2m = u+g, q < 2ᵐ and u ≥ ⌊log₂ e⌋+3. Let r = u−a ≥ 2, Δ = 2ʳ−k and B = max(L+r,m). With |X| = 2^⌊(u+3)/2⌋ ≤ 2ᵐ, the signed equation gives

    q + X + ek = 3 + 2ᵘ,
    eΔ = c·2ʳ + q + X − 3.

By [Hyssop](../hyssop/HyssopRange.lean), k ≡ 2 modulo 4, hence |Δ| ≥ 2. Thus [2ᵃ ≤ e|Δ| < 4·2ᴮ](SundewSize.lean), which [gives](SundewDistance.lean) a ≤ B+1 and |Δ| < 2^(B+3−a).

Take w = min(a,r), t = u−2w and δ = 3+cΔ. Both 2ᵃ and 2ʳ are multiples of 2ʷ, as is X. The [signed identity](SundewResidue.lean) therefore implies

    q ≡ δ  modulo 2ʷ,      |δ| ≤ 2^(L+B+4−a).

This [supplies the input](SundewData.lean) to [Starwort](../starwort/README.md). Neither sign of Δ is assumed.

## Recovering the logarithm

Put x = u+g+2L+2−2a and S = ⌊w/(g+t+1)⌋. The [linear inequalities](SundewCosts.lean) from a ≤ B+1 give x ≥ L, t ≤ x+g+2 and L+B+9−a ≤ x+8. It follows that

    324⌊log₂ S⌋ ≤ 16888 + 295(x+8),
    a ≤ w+t ≤ (S+2)(2g+3)(x+1).

Use [324⌊log₂(x+1)⌋ ≤ 29x+900](SundewLog.lean). With the three units of rounding allowed by the product estimate and log₂ 0 taken as zero, we get

    324(⌊log₂ a⌋−⌊log₂(2g+3)⌋−x) ≤ 21120 < 324·66.

The [integer bound](SundewWrap.lean) is therefore 65. [Substituting x](SundewRecord.lean) gives 67.

## Checks

`python3 -B check.py` tests 14,625 signed identities, 852 size cases and 5,000 logarithmic thresholds. Seven sign combinations occur. Positive c and X with negative Δ would force q < 0 since q = 3 + 2ᵃΔ − ck − X. These examples test the arithmetic, with no claim that they come from actual height failures.

The Lean stage contains 10 modules and 18 theorem reports. Use `bash replay.sh /absolute/path/to/fresh/scratch` with the previous dependencies or `bash verify-all.sh` for the cumulative chain.
