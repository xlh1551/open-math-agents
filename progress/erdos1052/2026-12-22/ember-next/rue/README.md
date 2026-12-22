# Rue | Prime exponents on either side of a power of two

Under the [restricted five-prime hypotheses](../camellia/README.md), put e = v₂(n), j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋ and u = e−2j. A [failure](../poppy/PoppyData.lean) means that a witness exists with 4h+s > e+15.

## Result

Suppose e is prime, a ≥ 56 and |e−2ᵃ| ≤ 15. [RueEndpoint](RueEndpoint.lean) proves the following necessary condition for failure.

    5s + 18⌊log₂ s⌋ ≤ 5u + 475.

In particular, given any b, all failures of this kind with s ≥ 2^⌈(5b+475)/18⌉ satisfy u ≥ s+b. For example, s ≥ 2⁴⁵ gives u ≥ s+67. This gain is unbounded but the thresholds are large. [Indigo](../indigo/README.md) supplies stronger bounds for smaller exponents.

For 1 ≤ c ≤ 15 with e+c = 2ᵃ and c ≤ 2ᴸ, [RueWidth](RueWidth.lean) strengthens the right side to 5(u+L)+445. Above the power of two the argument uses [Quinoa](../quinoa/README.md). Neither result proves the general height or cost bound. Erdős 1052 remains open.

## Why the positive sign is different

Here Qd ≡ 1 modulo 2ʷ. An arbitrary positive inverse can have a periodic expansion compatible with the run lengths in d−1. We use the special form of Q.

When 2a ≤ u+1 the logarithmic inequality follows from 4x ≤ 2ˣ+4. Otherwise u is odd and u+3 ≤ 2a. Write u = a+r, w = (u+3)/2. [Hyssop](../hyssop/README.md) yields r ≥ 47 and k+t = 2ʳ. In the notation of [Ginger](../ginger/README.md), 2m = u+g and a+17 ≤ m. The bounds 2^(m−2) < q < 2ᵐ and q = 2ᵃt+ck+3 ± 2ʷ give 6 ≤ ct ≤ 2^(r−14). Thus [RueSize](RueSize.lean), [RueInverse](RueInverse.lean) and [RueBound](RueBound.lean) give

    Q = ck+3 = c2ʳ−E,    E = ct−3 ≥ 3,    2¹⁴ E ≤ 2ʳ,
    Qd ≡ 1 modulo 2ʷ,    1 < Q < 2^(r+L).

## Excluding every short period

Suppose 0 < l < w and QF = 2ˡ−1. Since Q > 2^(r−1), write l = r+T. Then 2ʳ(cF−2ᵀ) = EF−1 > 0. [RueRatio](RueRatio.lean) gives T ≥ 10 and

    2ᵀ < cF,    16384 cF < 16384·2ᵀ + F.

[RueParity](RueParity.lean) uses the inverse modulo 2^(l+1) to show d+F = 2ˡP with P odd. Therefore the low l bits of d−1 complement those of F.

* For odd c from 3 to 15, ⌊F/2^(T−10)⌋ = ⌊1024/c⌋. The ten bits of d−1 at that position give one of 682, 819, 877, 910, 930, 945, 955. Each has a run of one, two or three ones bounded by zeros. [RueTable](RueTable.lean) checks all seven exclusions in the Lean kernel and [RueDigits](RueDigits.lean) applies them.
* For c = 1, 2ᵀ < F < 2^(T+1), so ⌊(d−1)/2ᵀ⌋+2 = 2ʳP. The run lemma forces r−1 to be divisible by four. Both a and u are odd, making r even.

This proves [RuePeriod](RuePeriod.lean). For xᵢ = ⌊(d−1)/2ⁱ⌋ and aᵢ = d−2ⁱxᵢ the new states satisfy Qaᵢ = 2ⁱzᵢ+1 with 0 ≤ zᵢ < Q. As in Quinoa, equal windows imply a short period. [RueWindows](RueWindows.lean) and the Quill sample count therefore give, for M = r+L,

    33ᴹ w ≤ 33ᴹ M + 2²³ 40ᴹ.

Apply Quinoa's logarithmic estimate with s = a−1 to finish.

## Verification

Run `python3 -B check.py` for 1,895 positive inverses, 132,908 short-period tests, 88,798 window checks, 56 actual periods and 10,001 threshold checks. These arithmetic examples test intermediate claims. They do not provide witnesses of failure.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. For the 13 Rue modules and 21 theorem reports run `bash replay.sh /absolute/empty/directory` with dependencies through Quinoa on LEAN_PATH. Clean stage replays used prebuilt portable and original dependencies. The cumulative portable build uses `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the cache overlay. The supplement contains only Rue.
