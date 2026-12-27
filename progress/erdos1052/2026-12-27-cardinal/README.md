# Bounding the prime powers outside the binary forest

Assume `FiveNoFive.Data n S`, where S is {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. Write e = ν₂(n). Let T start with the ordinary prime factors of 2^e + 1 and include all ordinary primes reached by following q to factors of q+1. An ordinary prime is an odd prime factor of n outside S.

For each prime s let j(s) be its multiplicity in the product of q+1 over T. Define

* K = ∑ over s ∈ S of j(s), and M = ∏ over s ∈ S of s^j(s).
* O is the set of odd prime factors of n outside T. For p ∈ O put $x_p = p^{\nu_p(n)}$ and P = ∏ over p ∈ O of xₚ.
* m = e + 1 − j(2).

For e ≥ 17, [crd_complete](CardinalComplete.lean) gives

$$S\subseteq O,\qquad |O|\le 7K,\qquad P\le 2^{2^{9K}},\qquad
\sum_{p\in S}\nu_p(n)\le\sum_{p\in O}\nu_p(n)\le 2^{9K}.$$

Thus for a fixed K there are only finitely many choices for P, including every repeated odd prime power. The estimate applies when e is prime, a case in which the [divisor count](../2026-12-27-canterbury/README.md) alone gives little information. It leaves K, e and the primes in T without an absolute bound. Erdős 1052 remains open.

## The exact equation

[Partition the prime factors](CardinalSplit.lean) into 2, T and O. Every prime in T occurs just once. The product of the terms x+1 over all full prime powers x of n equals 2n by unitary perfection. In that identity, [the binary forest contributes](CardinalBalance.lean)

$$(2^e+1)\prod_{q\in T}(q+1)=2^{j(2)}M\prod_{q\in T}q.$$

Every xₚ for p ∈ O is odd, so the remaining factors xₚ+1 require at least |O| powers of two. Thus j(2)+|O| ≤ e+1. Cancelling the forest gives [crd_range](CardinalRange.lean), without any lower bound on e beyond the hypotheses of `Data`,

$$M\prod_{p\in O}(x_p+1)=2^m P,\qquad |O|\le m\le 7K.$$

The last inequality follows from $2^e < 2^{j(2)} M$ and M ≤ 79^K ≤ 2^(7K).

## Removing the smallest factor

Consider any list of t positive integers satisfying A∏(x+1) = B∏x with B positive. For t > 0 and minimum u, [crd_min](CardinalMin.lean) proves

$$A<B,\qquad A(u+1)\le Bu,\qquad (B-A)(u+1)\le tB.$$

The last inequality follows by bounding the deficit of ∏ x/(x+1) from one by the sum of the individual deficits. In particular u ≤ dB for any fixed d ≥ t. Removing u preserves the equation with the pair A(u+1), Bu. The new denominator satisfies d·Bu ≤ (dB)². [Inducting on the number of factors](CardinalBound.lean) gives

$$dB\prod x\le (dB)^{2^t}.$$

Take A = M, B = 2^m and d = m. Since S ⊆ O, m is positive. For e ≥ 17, [Avena](../2026-12-27-avena/README.md) gives K ≥ 3. The [last comparison](CardinalScale.lean) uses m·2^m ≤ 2^(14K) and 14K ≤ 2^(2K). Finally each p in O is at least two, giving the exponent sum by comparison with P.

## Arithmetic checks

The [test script](check.py) verifies the minimum and product inequalities on 20,349 multisets at two scales, including 13,464 with ties. It also checks 3,092 odd multisets whose product of x/(x+1) has a power of two as denominator after cancellation. These [sample checks](independent.log) concern the arithmetic of the equation, independently of the hypotheses on n.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 7 modules and 18 matching named axiom reports. The [kernel replay](kernel.log) checked all 34 declarations, including 32 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md) and [Canterbury](../2026-12-27-canterbury/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CanterburyComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
