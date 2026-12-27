# Two small primes control the contribution of each quotient

For the restricted cases `FiveNoFive.Data n S`, let e = ν₂(n) ≥ 17 and K be the total multiplicity of factors from S among all successors q+1 in the original binary forest. The two supports are {11, 17, 19, 41, 79} and {11, 17, 19, 53, 79}.

[bov_complete](BouvardiaResult.lean) supplies a prime 31 ≤ p ≤ e with p ≡ 1 modulo 6, `ArnSeed n S p` and U(p) = (2^p+1)/3 composite. For some integer m ≥ 2,

**e² ≤ p^m and m⁶ ≤ 64·4⁶·2^(K−1).**

For K ≤ 20 the upper bound on m⁶ is 2³⁷ < 72⁶, so m ≤ 71. In particular [bov_twenty](BouvardiaComplete.lean) gives **e ≤ p³⁶**, improving the previous [p⁸¹ bound](../2026-12-27-bartonia/README.md). The estimates concern a prime obtained by descent. There is no absolute bound on this prime or on K here. Erdős 1052 remains open.

## Count 7 and 31 once each

In addition to the usual odd cost, [mark](BouvardiaMark.lean) each occurrence of 7 or 31 as a vertex. For a forest T the augmented count is

**C*(T) = oddCost(S,T) + |T ∩ {7,31}|.**

It adds at most two to the total and is additive across disjoint subforests. This small change forces both costs in the [Bartonia argument](../2026-12-27-bartonia/README.md) to increase by at least two at every proper restriction along the chain.

For u dividing b and 13 ≤ u < b, take the quotient F of the values at b and u of either U or H, with H(b) = (2^(5b)+1)/(11·(2^b+1)). In the respective settings, [Near](BouvardiaNear.lean) puts F within relative error 1/8192 of 2^h, where h is b−u or 4(b−u). Earlier results supply positive ordinary cost. Suppose this cost is exactly one and neither 7 nor 31 occurs.

1. The [balance equation](BouvardiaPrice.lean) gives R = F/(2^j·z) for the product R of r/(r+1) over the forest, with z ∈ S and a unique paying vertex.
2. [Leaves](BouvardiaLeaves.lean) and [Mark](BouvardiaMark.lean) bound the total weight 1/(r−1) from the other terminal vertices by 1/84. Their successors are powers of two with odd exponents above five. The paying vertex contributes at most 1/20. Thus R ≥ 1−2(1/84+1/20) ≥ 7/8.
3. Since R ≤ 1, [Window](BouvardiaWindow.lean) leaves only z = 17 and h−j = 4. Then the paying prime has successor divisible by 34. Its successor cannot be 34 because 33 is composite. The weight is at most 1/66, giving R ≥ 189/200. This contradicts R ≤ 8193/8704.

Consequently [Double](BouvardiaDouble.lean) gives augmented cost at least two. [Strict](BouvardiaStrict.lean) applies the result to both families.

## Transferring the improvement

At a prime step t = 5f+2, let v be the largest prime factor of f. [Powers](BouvardiaPowers.lean) produces k ≥ 1 with f ≤ v^k. The two chains each contribute at least 2(k−1). Adding the factor 11 and the first positive H cost gives at least 4k−2 in total.

An exponent x in v² ≤ p^x becomes kx+1 in the upper bound for t². [Descent](BouvardiaDescent.lean) uses (kx+3)⁶ ≤ (x+2)⁶·2^(4k−2). At the [outer step](BouvardiaTop.lean) the original chain alone contributes at least 2(k−1), and [Number](BouvardiaNumber.lean) gives k⁶ ≤ 64·2^(2(k−1)).

The finer [bov_result](BouvardiaResult.lean) has exponent K+2−C*(T) on the right side for the unique passing set T at p. The [cost-three theorem](../2026-12-27-avena/README.md) gives C*(T) ≥ 3.

The [independent calculation](check.py) checks the two rational lower bounds, the sole remaining pair (17,4), [929 quotient comparisons](independent.log) and a finite grid of growth estimates. The proofs have no sampling cutoff.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 14 modules and 34 matching named axiom reports. The [kernel replay](kernel.log) checked all 122 declarations, including 119 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md) and [Bartonia](../2026-12-27-bartonia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With BartoniaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
