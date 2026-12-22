# Vervain | A power saving in height for almost all exponents

## The result for Erdős 1052

Use the restricted five-prime hypotheses [FiveNoFive.Data n S and CamelliaFree n S d](../camellia/README.md). Write e = v₂(n), j = ⌊log₂ d⌋+1 and let h = bayHeight d be the least odd integer at least j−⌊log₂(2^j−d)⌋. Define the gap G = e+4−4h.

**For each fixed integer k ≥ 2, the inequality G^k > e^(k−1) holds outside a set of exponents of natural density zero.** There is no restriction on j. The exceptional set is independent of the witnesses n,S,d.

More precisely, let t = ⌊log₂ N⌋. There is a set E ⊆ {1,…,N} satisfying

    t |E| ≤ (1+8k·2^(8k)) N.

For every e ≤ N outside E, every admissible witness satisfies

    e^(k−1) < (e+4−4h)^k.

For example, for k = 2 we have **4h < e+4−√e** outside a set with t |E| ≤ 1,048,577 N. The constants are large. This last count improves on the trivial bound |E| ≤ N only once t > 1,048,577.

[Finite exceptional set](VervainCut.lean) · [General theorem, density and five-prime transfer](VervainUniform.lean) · [Original logarithmic target](../umber/README.md)

The density is among positive integers. The explicit exceptional set is an arithmetic superset of possible failures and contains every prime exponent. In particular the estimate does not give relative density zero among prime exponents or among exponents represented by admissible witnesses. The argument does not settle the pointwise logarithmic estimate, the original cost estimate or Erdős 1052.

## Scope for forests

Consider a nonempty [NettleForest](../nettle/NettleForest.lean) with root product d dividing 2^e+1 for odd e. Here j is the forest width and h the cost of its least label. Put p equal to the least prime factor of e. The same set E works simultaneously for forests with any of the following properties.

* All labels are prime.
* The root product d is prime.
* With U = 2^(e/p)+1, the product Ud divides 2^e+1. This includes gcd(U,d) = 1 since U divides 2^e+1.

The [algebraic lemma](VervainSide.lean) also handles U dividing d by replacing x with −x. For an actual odd-exponent forest, 3 divides U and 3 does not divide d. Thus this sign case adds no such forests. The composite-label result can still leave out divisors that split U across d and its complement.

## Proof of the power saving

**Step 1. Control by a factor.** Work first with any p > 1 dividing e and a forest satisfying the corresponding hypotheses. Put v = e/p and u = |e−2j|. Use [Tansy's](../tansy/README.md) numbers

    L = 9⌊(p+5)/4⌋p,       K = 4L+1,       C = K(3K+1).

The [transfer](VervainTransfer.lean) proves e ≤ (10+4w)L whenever w ≥ max(⌊log₂ p⌋,G+8,u). For the complementary divisor hypothesis, write B = 2^u, H = 2^((e+u)/2), P ∈ {1,B} and 2Y = x+q. The Poppy and Reed equations give

    Pd(H+Y) = B(2^e+1),       2Pd+x = 2H+q.

If Ud divides 2^e+1, cancel d and use gcd(U,P) = 1. This gives U dividing H+Y, as needed for Sedge's numerical theorem. If U divides d the second identity instead gives U dividing −x+q+2H, and the square equation is unchanged. For the prime hypotheses, a violation of the transfer forces a single leaf, prime d and d > U by Tansy's estimates. This implies gcd(U,d) = 1.

Take W = max(10L,G+8). Then W ≤ KG and e ≤ K·max(W,u). For u ≤ W we have e ≤ K²G. Otherwise square e ≤ Ku and use [Hibiscus](../hibiscus/HibiscusAll.lean), which allows composite labels, to get u² < 2eG. In both cases [VervainFactor](VervainFactor.lean) gives

    e < CG ≤ 256a⁴G      for any a ≥ max(256,p).

**Step 2. An arithmetic exceptional set.** Take p = minFac(e) and a = max(256,p). If G^k ≤ e^(k−1), then

    e^k < (256a⁴)^k G^k ≤ (256a⁴)^k e^(k−1).

Thus e < (256a⁴)^k. The [set used in the proof](VervainCut.lean) consists of all 1 < e ≤ N with this last property. It requires no forest search.

**Step 3. Count the exponents.** For t ≥ 56k, set b = ⌊t/(8k)⌋+1 and D = 2^b. Then b ≥ 8 and N < D^(8k). Exponents in E with least prime factor at most D lie in the interval up to M = (256D⁴)^k. [VervainGrowth](VervainGrowth.lean) proves tM ≤ 2^t ≤ N using t ≤ 2^⌊t/4⌋ and ⌊t/4⌋+(8+4b)k ≤ t.

For exponents with all prime factors above D, [Umber's divisor count](../umber/UmberDivisors.lean) gives at most 2^(8k−1) divisors with all factors above D per positive integer through N. The [double count](VervainDensity.lean) therefore bounds the number of remaining exponents multiplied by b by 2^(8k)N. Combine the two parts using t < 8kb. For t < 56k the trivial bound |E| ≤ N suffices.

## Uniqueness and the logarithmic estimate

There is also a separate, sharper count for the original logarithmic target. Let P(N) be the number of distinct pairs (e,d) with odd e ≤ N admitting a forest with prime labels, d dividing 2^e+1, and 4h+⌊log₂ e⌋ > e+15. [VervainCount](VervainCount.lean) proves

    ⌊log₂ N⌋ P(N) ≤ 160N.

For this count the projection to e preserves cardinality exactly. If 128G ≤ e, [VervainHeight](VervainHeight.lean) gives a single leaf, 8u < e and (2^j−d)2^h ≤ 2·2^j. Two forests at the same e satisfying this gap condition have widths j and j′ with both heights at least max(e−j−j′,0)+4. [Quill's product obstruction](../quill/QuillObstruction.lean) shows that their product of root values cannot divide 2^e+1. This also excludes the square of a single root value. For prime root values this gives [uniqueness](VervainUnique.lean).

Every logarithmic failure satisfies 128G ≤ e, and a single leaf forces the root value itself to be a node. Thus for prime labels each exceptional d is prime. The coefficient 160 follows from Tansy's bound e < 128a⁴⌊log₂ e⌋ for such failures and exactly the Umber count. This part counts actual exceptional pairs. The power-saving bound above counts a larger, explicitly defined set of exponents.

## Verification

The 15 new modules have 39 public theorem reports. Two clean replays used separate empty directories and the portable and original prebuilt dependencies. [audit.py](audit.py) checks every reported name and allows only propext, Classical.choice and Quot.sound. [check.py](check.py) independently tests 68,850 dyadic boundary cases, 499,808 numerical width and height cases and 960 signed algebraic examples. These examples are auxiliary tests and need not come from forests.

For a full replay use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Put Mathlib and its dependencies on `LEAN_PATH`, choose scratch for `TMPDIR` and run `bash ember-next/vervain/verify-all.sh` from the complete archive root. The original route additionally requires `CAMELLIA_FULL_UPSTREAM=1` and the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport on `LEAN_PATH`. Only that route checks the optional original-only index corollaries in Reed and Sedge.

See [NEXT](NEXT.md) for the remaining research questions.
