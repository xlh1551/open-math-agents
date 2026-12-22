# A bound independent of the period quotient

[SileneLimit](SileneLimit.lean) proves that a putative height failure satisfying Ivy and the [Osmanthus hypotheses](../osmanthus/OsmanthusPeriod.lean) must have

    J < a + 226ℓ + 3

whenever D divides (2^ℓ−1)², gcd(D, |ξ|) = 1, Dd ≡ ξ modulo 2ᴶ and |ξ| < 2ᵃ. The estimate is uniform in T = D/gcd(D,2^ℓ−1). The old estimate using a full period was J < a + ℓT + 3 for T ≥ 8. The new one improves that estimate for T > 226. The divisibility assumption comes from [Senna](../senna/README.md) for reduced ratios.

## Finding eight remainders

For T ≤ 7 use the small-period argument of [Primrose](../primrose/README.md), and for 8 ≤ T ≤ 16 use its full-period bound. Otherwise assume J ≥ a + 226ℓ + 3. Take the remainders zᵢ of [Primrose](../primrose/PrimroseState.lean) at bit positions tᵢ = a + ℓi, for 0 ≤ i ≤ 224. We know 0 < zᵢ < D and zᵢ ≡ (1 + Λ)zᵢ₊₁ modulo D, with Λ = 2^ℓ − 1. Since D divides Λ², [induction](SileneAffine.lean) gives

    zᵢ + iΛz₀ ≡ z₀  (mod D).

No positive index up to 16 returns to z₀, by the order condition. Put X = Λz₀. Sort the first 17 multiples of X modulo D into [16 equal intervals](SileneBins.lean). The difference of a pair in one interval gives an index step h ≤ 16 with hX ≡ ±y modulo D and 0 < 16y < D.

From index 112 we can take [seven steps in either direction](SileneExchange.lean). Select the direction increasing the remainders if z₁₁₂ ≤ D/2 and the decreasing direction otherwise. The remainders never wrap around. Reversing the latter list gives an [integer progression](SileneProgression.lean) A + ky, 0 ≤ k < 8.

## The forbidden digits

Write y = 2ᵛb with b odd. We have 2ᵛ ≤ y < D ≤ Λ² < 2^(2ℓ). Thus v+3 bits remain even at the last of the 225 positions. Let Yₖ = ⌊(d−1)/2^tᵢ⌋ for a position with remainder A + ky. The [state congruences](SileneSweep.lean) give

    DYₖ + A + ky ≡ 0  (mod 2^(v+3)).

As D is odd the Yₖ agree modulo 2ᵛ. If two of their quotients by 2ᵛ agree modulo 8, the Yₖ agree modulo 2^(v+3). Cancelling 2ᵛ and then b [forces the indices to agree modulo 8](SileneDistinct.lean). Hence [all eight patterns occur](SileneDigits.lean), including 010, which [Iris](../iris/IrisWord.lean) forbids at every shift of d−1.

## Checks

`python3 -B check.py` tests 7,126 sweeps by direct modular inversion. It covers both signs and directions, up to v = 6. These are arithmetic examples. The Lean proof covers the full conditional statement, with 8 modules and 11 theorem reports. Use `bash replay.sh /absolute/path/to/fresh/scratch` with the previous dependencies or `bash verify-all.sh` for the cumulative replay.
