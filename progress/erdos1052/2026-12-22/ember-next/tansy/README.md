# Tansy | A linear height saving for any fixed factor

## Scope and result

Let F be a nonempty [NettleForest](../nettle/NettleForest.lean) with prime labels and root product d dividing 2^e+1 for odd e. Write j for its width and h for the cost of its least label. For **any** divisor p ≥ 3 of e put

    G = e+4−4h,     u = |e−2j|,       k = ⌊(p+5)/4⌋,
    L = 9kp,        K = 4L+1,         C = K(3K+1).

[TansyBound](TansyBound.lean) proves

    4Ch+2e < C(e+4).

For each fixed p this improves the coefficient of e in the height bound by 1/(2C). No exception hypothesis or five-prime support condition is needed. In particular **4h+⌊log₂ e⌋ ≤ e+15** whenever C·max(⌊log₂ e⌋−12,0) ≤ 2e.

On the upper side e < 2j, [TansyHeight](TansyHeight.lean) gives the stronger alternative

    e ≤ (10+4⌊log₂ p⌋)L     or     16Lh+e ≤ (4e+58)L.

For p < 4096 the second inequality always holds on this side.

## Consequences for Erdős 1052

[TansyData](TansyData.lean) gives the linear bound and the small-p upper-side result for [FiveNoFive.Data n S and CamelliaFree n S d](../camellia/README.md), e = v₂(n), j = bayWidth d and h = bayHeight d, for all p > 1 dividing e. Set s = ⌊log₂ e⌋. An exceptional pair (e,d) violates 4h+s ≤ e+15.

* For every p ≥ 256 dividing an exceptional exponent, [e < 128p⁴(s−12)](TansyCoefficient.lean). More generally replace p on the right by any a ≥ max(p,256).
* If e ≥ 2^64 then [e < p⁵](TansyCount.lean) for **every** p > 1 dividing e. Taking the least prime factor shows that e has at most four prime factors counted with multiplicity. This improves the threshold 2^75 in [Sedge](../sedge/README.md) and holds on the portable route.
* If e < 2j then Jade excludes prime e. For p the least prime factor, [e ≤ (4s−6)L](TansyUpper.lean).

The logarithmic estimate for arbitrary e, the cost bound and Erdős 1052 remain open. For a prime exponent, taking p = e does not yield a useful uniform saving.

## Proof of the forest bound

1. For w ≥ max(⌊log₂ p⌋,G+8,u) the [transfer](TansyTransfer.lean) gives e ≤ (10+4w)L. If this fails then e > 100w since L ≥ 54. The Peony and Nettle bounds [exclude a second leaf](TansyInput.lean), making d a prime. Since 3(e/p) ≤ e and 100u < e we have j ≥ e/p+2. Thus 2^j < 2d gives d > 2^(e/p)+1. The Kalmia equations give q²·2^(4h) < 2^(e+u+12), so q ≤ 2^w. [TansyDivisor](TansyDivisor.lean) uses Poppy's square and the complementary divisor congruence to apply SedgeNumeric. Taking base-two exponents proves the transfer. On the upper side, Gardenia gives u ≤ G+2 once there is a single leaf. The same contradiction therefore works with w ≥ max(⌊log₂ p⌋,G+8).
2. Set W = max(10L,G+8). Fern gives G ≥ 3, so ⌊log₂ p⌋ ≤ W ≤ KG. Whenever w ≥ W, the transfer gives e ≤ Kw. If e < 2j or u ≤ W we can take w = W, yielding e ≤ K²G. Otherwise take w = u and use [Iris](../iris/IrisForest.lean) to get 2u² < (3e+u)G ≤ (3K+1)uG. Cancelling u gives 2e < K(3K+1)G. [TansySquare](TansySquare.lean) handles the two cases explicitly. The extra 1 in K absorbs the term 10L.
3. A separate [width estimate](TansyForest.lean) trades the exact constant for a simple multiple of p². With w = max(16,⌊log₂ p⌋,G+8,u) it gives e ≤ Ap²w, where A is 28 for p = 3, 18 for 5 ≤ p < 13, 14 for 13 ≤ p < 89, and 11 for p ≥ 89. Omit u from w on the upper side.

For an exception G ≤ s−12. When a ≥ max(256,p), 5K ≤ 46a² and 5(3K+1) ≤ 139a², so C ≤ 256a⁴. If e ≥ 2^64 and p⁵ ≤ e, taking a = max(p,256) gives a ≤ 128(s−12). It follows that 2^s ≤ e < (128(s−12))⁵, impossible by induction from s = 64.

## Verification

The 12 new core modules carry 34 theorem reports. They were compiled in separate empty directories against both portable and original prebuilt dependencies. The [audit](audit.py) checks each public theorem and its axiom report. The optional original-only modules from Reed and Sedge are checked separately.

For a full replay use Lean 4.33.1 with built Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/tansy/verify-all.sh` from the complete archive root. For the original route set `CAMELLIA_FULL_UPSTREAM=1` with the original project dependencies, including the two index classification modules from the [Sedge instructions](../sedge/README.md).
