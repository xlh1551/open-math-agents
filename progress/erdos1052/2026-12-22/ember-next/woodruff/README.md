# Woodruff | Height bounds when a divisor splits across two factors

For a nonempty [NettleForest](../nettle/NettleForest.lean), let d be its root product, j its width and h the cost of its least label. Suppose e is odd and d divides 2^e+1. Fix **any** p > 1 dividing e and write

    v = e/p,  U = 2^v+1,  D = (2^e+1)/d,  G = e+4−4h,
    L = 9⌊(p+5)/4⌋p,  K = 4L+1,  C = K(3K+1).

[WoodruffFactor](WoodruffFactor.lean) proves **e < CG** whenever U divides Md or MD for some positive integer M satisfying either of these bounds.

* M ≤ e⁸.
* M ≤ 2^ℓ for some integer ℓ ≥ 0 with 16ℓ² ≤ e.

The theorem retains both prime hypotheses from [Vervain](../vervain/README.md). Either all labels prime or d prime suffices independently of M. It also gives e < 256a⁴G for every a ≥ max(256,p). The coefficient is unchanged.

Take p to be the least prime factor of e. Then for every fixed k ≥ 2, [woodruff_global](WoodruffPower.lean) proves **e^(k−1) < G^k** for all these forests outside the same [exceptional set](../vervain/VervainCut.lean) as in Vervain. Up to N its size times ⌊log₂ N⌋ is at most (1+8k·2^(8k))N. The larger class includes composite root products. For the prime-labelled forests arising from the five-prime hypotheses the previous estimate already applied. This extension gives no new restriction on prime exponents, which all lie in the exceptional set.

## Why the coefficient survives

[WoodruffSide](WoodruffSide.lean) multiplies the two identities of Vervain by M. In its notation Pd(H+Y) = B(2^e+1) and P is coprime to U, so U dividing MD gives U dividing M(H+Y). Together with the alternative U dividing Md, the existing sign lemma gives a signed integer z = ±Mx with

    z + Mq + 2MR T^n ≡ 0  (mod U).

Here T = 2^v, n = (p−1)/2 and H = R T^n. [WoodruffScale](WoodruffScale.lean) shows that the square relations survive the changes R ↦ MR, q ↦ Mq, B ↦ M²B. A bound 2^w on B and q becomes 2^(w+2ℓ). Thus [WoodruffDivisor](WoodruffDivisor.lean) and [WoodruffTransfer](WoodruffTransfer.lean) yield e ≤ (10+4(w+2ℓ))L for w = max(10L,G+8,u) with u = |e−2j|.

Assume e ≥ CG. Then e ≥ 9K² since G ≥ 3. For M ≤ e⁸ take ℓ = 8(⌊log₂ e⌋+1). As K ≥ 217, we have e ≥ 423801, enough to ensure 16ℓ² ≤ e for the first binary bin. [WoodruffPoly](WoodruffPoly.lean) proves the inequality for higher bins by induction.

We now have 12Kℓ ≤ e by squaring. Absorbing 10L in the transfer gives e ≤ K(w+2ℓ), hence 5e ≤ 6Kw. If w = max(10L,G+8) then w ≤ KG, contradicting e ≥ 3K²G. If w = u, then 25e² ≤ 36K²u² < 72K²eG by [VervainGap](../vervain/VervainGap.lean), again impossible. See [WoodruffSlack](WoodruffSlack.lean), [WoodruffSquare](WoodruffSquare.lean) and [WoodruffBound](WoodruffBound.lean).

## Examples and scope

[check.py](check.py) verifies two arithmetic examples for which both unscaled divisibilities fail. Neither is a height failure.

* For e = 165, p = 33, U = 33 the path 31 → 61 → 121 has costs 5,1,1. The root d = 121 divides 2^e+1, and U divides 3d but does not divide 3D. This demonstrates the negative sign at the fixed p and M = 3. Here p is composite and is not the least factor. Other multipliers work for the positive sign. This e is outside the five-prime data.
* For e = 313649, p = 7 is the least prime factor. The path 6·2^i+1 for 0 ≤ i ≤ 20 has d = 6291457 = 347·18131. With M = 347 we get U dividing MD alone. See [the original example](../vervain/NEXT.md).

## Verification

Ten Lean modules have 17 theorem reports. Each was replayed in two empty directories with prebuilt portable and original dependencies. [audit.py](audit.py) checks names and axiom lists. The independent arithmetic checks cover both paths, 225 coefficient boundaries, 4079 logarithm bins and 3600 scaled identities over integers. The integer tests do not assume all inputs arise from forests.

For a full replay use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies built on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/woodruff/verify-all.sh` at the complete archive root. The optional original route requires `CAMELLIA_FULL_UPSTREAM=1` and the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.

[Next steps](NEXT.md) concern the still open pointwise logarithmic estimate, cost bound and Erdős 1052.
