# Two bounds from counting binary windows

For a [failure](../camellia/README.md) with a [Ginger record](../ginger/GingerData.lean), put e = v₂(n), j = bayWidth d, s = ⌊log₂ e⌋ and u = e−2j. The record provides k and q. Let A be positive odd, c a signed integer and Ae ≡ c modulo 2ˢ. Choose R satisfying

    R ≥ 16,    A ≤ R,    2k ≤ R,    4|3A−ck| < R.

[QuercusBounds](QuercusBounds.lean) proves both

    s⁴ < 2⁴⁴ R⁷,
    324⌊log₂ s⌋ ≤ 16888 + 295a,    where a = ⌊log₂ R⌋+1.

The first bound improves on the exponential threshold in [Marigold](../marigold/README.md). The second has a large constant but eventually gives a better exponent, since 295/324 < 1. The record is available at every prime failure. Neither conclusion rules out general failures.

## Proof

For any family of finite sets containing all m-bit windows of d−1, write C(m) for the set size. With s ≥ 16a+40 we obtain [two lengths](QuercusWindows.lean) satisfying

    1 ≤ ℓ ≤ C(a−2),    m ≤ 2(a−2)+2+⌊log₂ ℓ⌋,
    s ≤ ℓ(34a+2C(m)).

Start with the [signed ratio](QuercusRatio.lean) P = ±A, Q = |3A−ck|. Keep cancelling shared primes until gcd(Q,|P|) = 1. The integral case contradicts [Kale](../kale/README.md). The [width calculation](QuercusRoom.lean) uses s² ≤ 2ˢ and s ≥ 16a+40 to get 2Rs ≤ 2ˢ ≤ e. This works even if R > s.

For Q > 1 put w = ⌊s/2⌋. The constant term of the expansion gives Qd ≡ P modulo 2ʷ. [Primrose](../primrose/README.md) with a−2 bits produces a first period ℓ ≤ min(Q,C(a−2)). If w is too short for this count, the displayed bounds already hold with ℓ = 1 and m = a−2.

For the second count take the [reduced denominator](../osmanthus/README.md) at n+2 ≤ 2ℓ. The extra factor T divides Q²(n+2). The [scale bounds](QuercusScale.lean) give T ≤ 2ᵐ for m = 2(a−2)+2+⌊log₂ ℓ⌋ ≤ 3a. Apply the Primrose bound to the reduced fraction at precision (n+1)w starting at nw+(3n+3)a+1. Subtract nw and use s ≤ 2w+1. This proves the two-length estimate.

## Constants

* [Ivy](QuercusIvy.lean) gives ℓ² ≤ 128R and C(m)² ≤ 256R²ℓ. As 2a ≤ R, squaring the two-length estimate gives s² ≤ 2700R²ℓ³. [Squaring again](QuercusFourth.lean) yields the first result. For s < 16a+40 the easier bound s ≤ 16R suffices.
* [Quill](QuercusQuill.lean) gives 33ᵐ C(m) ≤ 2²³ 40ᵐ. Put L = ⌊log₂ ℓ⌋ and M = 2a+L−2. Using 33ᴹ M ≤ 8·40ᴹ gives 33ᴹ(34a+2C(m)) ≤ (2²⁴+272)40ᴹ. [Multiply the estimates](QuercusLog.lean) before taking logs, using 40¹⁸ ≤ 2⁵ 33¹⁸ and (2²³(2²⁴+272))¹⁸ < 2⁸⁴⁷. Then 18L ≤ 404+5a and 18⌊log₂ s⌋ ≤ 826+15a+5L. Eliminating L gives the second result. Its negation would force ⌊log₂ s⌋ ≥ 52 and a ≤ 2⌊log₂ s⌋, so s ≥ 16a+40 as required.

## Verification

The command `python3 -B check.py` checks 1,095 numerical bounds for each word family plus 9,996 precision boundaries, using exact integers. The Lean replays check 10 modules and 23 theorem reports on prebuilt dependencies. Run `bash replay.sh /absolute/path/to/fresh/scratch` or use the cumulative `bash verify-all.sh` for a separate rebuild.
