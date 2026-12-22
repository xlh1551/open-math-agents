# Prime exponents with signed rational offsets

Assume the [restricted five-prime setting](../camellia/README.md). Set e = v₂(n), s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d, u = e−2j and b = u−s. A failure means 4h+s > e+15. Suppose e is prime, A positive odd and Ae ≡ c modulo 2ˢ.

## Positive c

Take 0 < c ≤ 2ᴸ. Either [threshold](RanunculusThreshold.lean) suffices,

    s⁴ ≥ 2⁴⁴(12A)⁷    or    324⌊log₂ s⌋ > 16888 + 295(⌊log₂(12A)⌋+1).

Then [any failure must satisfy](RanunculusPrime.lean)

    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 437.

[The height form](RanunculusHeight.lean) concludes 4h+s ≤ e+15 if the reverse strict inequality holds. For the exact form Ae = 2ᵃ+c with 0 < c < A the congruence follows automatically. For A ≤ 127 use [Jacaranda](../jacaranda/JacarandaFraction.lean) for that exact form without a size threshold.

For example, at A = 129 the first condition starts at s = 782,400,512. The earlier [Marigold](../marigold/README.md) condition was s ≥ 2³³⁰²⁴. Both thresholds concern the logarithm s of e. The second new condition eventually permits A growing faster than s.

For A > 1, suppose ck < 5A for the [Ginger](../ginger/GingerData.lean) coefficient k. Then 4|3A−ck| < 12A, k < 5A and we can apply [Quercus](../quercus/README.md) with R = 12A. Either threshold contradicts the corresponding bound there. Thus ck ≥ 5A and [the Jacaranda count](../jacaranda/JacarandaNegative.lean) applies. For A = 1 apply its rational form directly.

## Signed c

For any integer c, choose L with A ≤ 2ᴸ and |c| ≤ 2ᴸ. Under the same congruence, [both inequalities](RanunculusSigned.lean) are necessary at a failure,

    4⌊log₂ s⌋ < 63 + 7(b+L),
    324⌊log₂ s⌋ ≤ 17773 + 295(b+L).

There is no size threshold for these two statements. In particular, for fixed A and c, b must grow at least as fast as (324/295) log₂ s up to an additive constant along any unbounded sequence of such prime failures. Existence of failures remains open.

The [negative-offset case](RanunculusOffset.lean) Ae+c = 2ᵃ with natural c always supplies the congruence for −c. For the general signed equality Ae = 2ᵃ+c it suffices that |c|+1 ≤ s. The [height form](RanunculusWidth.lean) concludes the desired inequality if either necessary bound fails.

The Ginger record gives b ≥ 3 and [Xenon](../xenon/XenonPrime.lean) gives 16k ≤ 17·2ᵇ. Therefore 4|3A−ck| ≤ (12/8+17/4)2^(b+L) < 6·2^(b+L). This [choice of R](RanunculusRadius.lean) satisfies all the Quercus hypotheses. Use 2⁴⁴·6⁷ < 2⁶³ and ⌊log₂ R⌋ = b+L+2.

## Verification

Use `python3 -B check.py` for 14,848 positive products, 1,020 size bounds and 14,790 signed boundary points. The numbers test the constants with integer arithmetic. The Lean replays check 7 modules and 12 theorem reports using prebuilt dependencies. Run `bash replay.sh /absolute/path/to/fresh/scratch` or the cumulative `bash verify-all.sh` for a separate rebuild. These results leave the unrestricted height inequality, cost and Erdős 1052 open.
