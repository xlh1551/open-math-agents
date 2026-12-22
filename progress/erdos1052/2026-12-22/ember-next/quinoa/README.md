# Quinoa | A growing width restriction for prime exponents

Use the [restricted five-prime hypotheses](../camellia/README.md). A failure `PoppyBad e d` has a witness with `FiveNoFive.Data n S`, `CamelliaFree n S d`, e = v₂(n) and 4h+s > e+15. Write h = bayHeight d, j = bayWidth d, s = ⌊log₂ e⌋ and u = e−2j. Assume **e is prime**. Earlier results give u ≥ s+3.

## Main estimates

For any 1 ≤ w ≤ ⌊(u+3)/2⌋ with e modulo 2ʷ at most 2ᴸ, put m = u−s+L+1. [QuinoaPrime](QuinoaPrime.lean) proves

    33ᵐ w ≤ 33ᵐ m + 2²³ 40ᵐ.

[QuinoaWidth](QuinoaWidth.lean) gives the following consequence whenever the residue of e modulo 2^⌈s/2⌉ is at most 2ᴸ. This includes e ≤ 2ˢ+2ᴸ.

    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 455.

Thus with L fixed, **u−s eventually exceeds every fixed bound** for failures just above a power of two. More precisely [QuinoaEndpoint](QuinoaEndpoint.lean) proves u ≥ s+b as soon as s ≥ 2ᵃ with 5(b+L)+455 ≤ 18a. For example s ≥ 2⁴⁵ and 0 < e−2ˢ ≤ 16 force u ≥ s+67. These thresholds are large. [Indigo](../indigo/README.md) gives complementary bounds that apply much earlier.

This is a necessary condition on failures. It leaves other prime exponents, the general height inequality, the cost estimate and Erdős 1052 open.

## Why the sampled blocks are distinct

Suppose d ≡ 1 modulo 8 and `Ivy (d−1)`, meaning that the runs of ones in d−1 have length divisible by four. Assume 1 < Q < 2ᵐ and 2ʷ divides Qd+1.

[QuinoaPeriod](QuinoaPeriod.lean) proves that Q cannot divide 2ʳ−1 for 0 < r ≤ w−2. Otherwise write 2ʳ = QF+1, so 0 < F ≤ 2^(r−1). As Q ≡ −1 modulo 4,

    Q(F+2ʳ)+1 = (Q+1)2ʳ

is divisible by 2^(r+2). Cancelling odd Q yields d ≡ F+2ʳ modulo 2^(r+2). This violates [Iris's forbidden block](../iris/IrisWord.lean) in d−1.

For 1 ≤ i ≤ w−m put xᵢ = ⌊(d−1)/2ⁱ⌋ and aᵢ = d−2ⁱxᵢ. [QuinoaState](QuinoaState.lean) gives zᵢ with

    Qaᵢ+1 = 2ⁱzᵢ,      0 < zᵢ ≤ Q,      Qxᵢ+zᵢ ≡ 0 modulo 2ᵐ.

If xᵢ and xⱼ agree modulo 2ᵐ for i < j, then zᵢ = zⱼ. The defining equalities force Q to divide 2^(j−i)−1, contradicting the previous result. Thus these m-bit windows are distinct. [QuinoaWindows](QuinoaWindows.lean) puts them in [Quill's sample set](../quill/QuillSamples.lean), whose size is at most 2²³(40/33)ᵐ.

## Connection with the prime case

Let c = e modulo 2ʷ. The [Xenon](../xenon/README.md) equation gives q+ck ≡ 3 modulo 2ʷ. Since qd ≡ 1, we get **Qd ≡ −1 for Q = ck−3**. Here c ≥ 1 and the residue table forces k ≥ 6. The Xenon bound on k gives k ≤ 2^(u−s+1), so Q < 2ᵐ. See [QuinoaSigned](QuinoaSigned.lean) and [QuinoaBound](QuinoaBound.lean).

Take w = ⌈s/2⌉. Since m ≤ 8(40/33)ᵐ, we obtain s ≤ 2²⁵(40/33)ᵐ. [QuinoaGrowth](QuinoaGrowth.lean) uses 40¹⁸ ≤ 2⁵ 33¹⁸ to give 18⌊log₂ s⌋ ≤ 450+5m. Substituting m gives the width estimate.

## Verification

Run `python3 -B check.py` here. It enumerates the permitted words through w = 36, testing 82,628 negative inverses, 2,592,104 candidate periods and 83,671 windows. It also checks 1,025 numerical bounds and 4,141 parameter thresholds.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Parsley on LEAN_PATH. The two clean stage replays use prebuilt portable and original dependencies respectively. The cumulative portable build uses `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the partial cache overlay. The supplement contains only Quinoa.
