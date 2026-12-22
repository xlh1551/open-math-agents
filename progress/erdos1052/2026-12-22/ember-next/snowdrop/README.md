# A sharper estimate for both signs of the offset

Use the [restricted height problem](INDEX.md) with e prime. Write s = ⌊log₂ e⌋, z = ⌊log₂ s⌋, j = bayWidth d and b = e−2j−s. Every failure of 4h+s ≤ e+15 has b ≥ 3 in this case.

[SnowdropSigned](SnowdropSigned.lean) proves that for **every** odd A ≥ 1 and integer c satisfying

    Ae ≡ c  modulo 2ˢ,       A ≤ 2ᴸ,       |c| ≤ 2ᴸ,

a failure requires

    18z ≤ 589 + 5(b+L).

[SnowdropWidth](SnowdropWidth.lean) gives the height conclusion if this inequality fails. There is no lower threshold on s. It includes [Ae+c = 2ᵃ for natural c](SnowdropOffset.lean). At z = 64 the minimum b+L implied by this estimate is 113. The earlier [Ranunculus](../ranunculus/README.md) estimates gave 28. Those estimates are still useful at smaller sizes.

A residue of small size can help rule out a width. For arbitrary e there is no known guarantee here of a suitable A and c with sufficiently small L. This is a necessary condition on possible failures, with no assertion of their existence.

## From a signed residue to a period

Use the auxiliary k from the [Ginger record](../ginger/README.md). For odd A and either sign of c with Ae ≡ c modulo 2ˢ, choose any integer R such that

    R ≥ 16,    A ≤ R,    2k ≤ R,    4|3A−ck| < R.

Put a = ⌊log₂ R⌋+1. [SnowdropBound](SnowdropBound.lean) gives **18z ≤ 574 + 5a**. Taking R = 6·2^(b+L) works by [the estimate on k](../ranunculus/RanunculusRadius.lean) and gives the stated result.

Suppose to the contrary that 18z > 574 + 5a. Then z ≥ 33 and s ≥ z² ≥ 16a+40. The [signed reduction](SnowdropRecord.lean) and [induction on Q](SnowdropRatio.lean) let us assume a fully reduced congruence Qd ≡ P modulo 2ʷ, with w = ⌊s/2⌋, P and Q odd, |P| ≤ R and 4Q < R. The unit case Q = 1 is excluded by Kale. [Keeping the identity α2ʷ = −PX](SnowdropShape.lean), where |X| is a power of two, ensures the coprimality needed in Senna.

## One count of binary words

Let m = ⌊log₂ Q⌋+1, r = a−m, and C(m) be the size of [Quill's sample set](../quill/QuillSamples.lean). It satisfies 33ᵐ C(m) ≤ 2²³ 40ᵐ. The [two cases](SnowdropWindows.lean) are as follows.

* If w < a + C(m) + m, then s ≤ 4a + 2C(m). Use 33ᵃ a ≤ 8·40ᵃ.
* Otherwise, [Primrose](../primrose/PrimrosePartial.lean) gives ℓ ≤ C(m) with Q dividing 2^ℓ−1. At the first failing coefficient n, [Senna](../senna/README.md) gives Q^(n+1) ∣ (2^ℓ−1)² and (3n+3)a ≤ 6ℓ(r+2). [Silene](../silene/README.md) now gives (n+1)w < nw + (3n+3)a + 1 + 226ℓ + 3. Thus s ≤ ℓ(12r + 484).

By [induction](SnowdropRate.lean), 33ʳ(12r+484) ≤ 484·40ʳ. Both cases therefore give

    33ᵃ s ≤ 484·2²³·40ᵃ.

Since 40¹⁸ ≤ 2⁵·33¹⁸ and (484·2²³)¹⁸ < 2⁵⁷⁵, the [logarithmic estimate](../quercus/QuercusLog.lean) contradicts 18z > 574 + 5a.

## Positive c

If 0 < c ≤ 2ᴸ, we can remove the restriction on the size of A from the conclusion by imposing the threshold

    574 + 5(⌊log₂(12A)⌋+1) < 18z.

Indeed for A > 1, ck < 5A would [allow R = 12A](SnowdropThreshold.lean), impossible. [Jacaranda then gives](SnowdropPrime.lean) 5s + 18z ≤ 5(e−2j+L) + 437. The A = 1 case uses Jacaranda directly. This applies to [Ae = 2ᵃ+c with c < A](SnowdropHeight.lean) and has a height corollary. For A = 2⁴⁰+1 the new threshold holds from s = 2⁴⁵, whereas neither previous Ranunculus threshold holds even at s = 2⁸⁷.

## Checks

Run `python3 -B check.py` for 32,130 window pairs, 4,967 size cutoffs, 5,000 offset lengths and 5,000 gap comparisons. The Lean stage has 12 modules and 17 theorem reports. Use `bash replay.sh /absolute/path/to/fresh/scratch` with prior dependencies, or `bash verify-all.sh` for the cumulative chain.
