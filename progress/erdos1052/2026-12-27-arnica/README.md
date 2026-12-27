# Quantitative descent using only the odd cost

Let `FiveNoFive.Data n S` hold and e = ν₂(n) ≥ 17. The two permitted sets of repeated odd primes are {11, 17, 19, 41, 79} and {11, 17, 19, 53, 79}. Put F(c) = 2^c+1. Start at the ordinary prime factors of F(e) and follow edges from q to ordinary prime divisors of q+1. An ordinary prime is an odd prime divisor of n outside S. Let K count, with multiplicity, all factors from S in the product of q+1 over this forest.

[arn_complete](ArnicaComplete.lean) strengthens [Armeria](../2026-12-27-armeria/README.md). It supplies a prime t ≡ 1 modulo 6 satisfying

**13 ≤ t ≤ e ≤ t^(2^(K−1)).**

At this same index t, F(t) divides n, avoids S and has all its prime factors in the original forest. The quotient Q = F(t)/3 is squarefree and composite. Every prime p dividing Q exceeds 2t and the order of −2 modulo p is t. At least two such primes are distinct. One is 3 modulo 8 and its successor is divisible by a prime z ∈ S with z ≡ 2 modulo 3.

No bound on the number of Mersenne vertices is needed. The result holds for all K. In particular [arn_beyond](ArnicaComplete.lean) proves that for K ≤ A and e > B^(2^(A−1)), some such composite quotient occurs at a prime index greater than B. The final index can leave the divisors of e. The argument neither bounds K uniformly nor rules out large composite quotients. Erdős 1052 remains open.

## Why the cost strictly decreases

Write U(c) = F(c)/3 for odd c. Write T(c) for the forest starting at the ordinary primes dividing U(c), and C(c) for its odd cost. In addition to the properties of [Aphelandra](../2026-12-27-aphelandra/README.md), [ArnSeed](ArnicaSeed.lean) requires

U(c) · ∏_{q ∈ T(c)} (q+1) ∣ 2n.

This condition holds at e and passes to divisors. [arn_witness](ArnicaResult.lean) retains it at the final prime t. Two kinds of steps matter.

1. If 3 ≤ b < c and b divides c, [arn_strict](ArnicaCost.lean) proves C(b) < C(c). Squarefreeness makes U(b) and H = U(c)/U(b) coprime. The [two forests](ArnicaDisjoint.lean) are disjoint because an ordinary prime cannot divide both a starting factor and a successor, or be the child of two distinct parents. Their costs add, and the forest of H has positive cost by the calculation below.
2. At a prime quotient q = U(u), write u = 5f+2 as in [Arctotis](../2026-12-27-arctotis/README.md). Then U(f) divides q+1. [Shift](ArnicaShift.lean) puts T(f) inside T(u) with q excluded. The extra successor q+1 supplies the required divisibility for f. Since 11 divides q+1, C(f) < C(u).

## The unpaid quotient would give incompatible bounds

Suppose the forest T of H had zero odd cost. Set A = 2^b, k = c−b and P = ∏_{r ∈ T} r/(r+1). By [balance](ArnicaBalance.lean) and [the ratio identity](ArnicaGap.lean), P = H/2^j where j is the total exponent of 2 in the successor product. The prime 3 is absent. Each leaf has the form 2^v−1 with v odd and at least 3.

The [leaf weights](ArnicaLeaves.lean) bound 1−P by twice the sum of 1/(r−1) over the leaves. The possible leaf 7 contributes 1/6 and all others contribute at most 1/21 in total. Hence [P ≥ 4/7](ArnicaWeight.lean). Since (A+1)H = A·2^k+1 and 1/2 < P ≤ 1, this forces j = k. Now P > A/(A+1), so every vertex exceeds A. Using the series bound again with leaf exponents strictly above b gives

21A(1−H/2^k) ≤ 16.

But the same left side is 21·A/(A+1)·(1−1/2^k), at least 49/3 since A and 2^k are at least 8. This contradiction proves [arn_quotient](ArnicaQuotient.lean).

## From strict decrease to the exponent

Keep the largest prime a of c and remove one prime factor of c/a at a time. Each removal uses at least one unit of cost. Thus [arn_power](ArnicaPower.lean) gives c ≤ a^(1+C(c)−C(a)) for a ≥ 13. At a prime quotient step u = 5f+2 we have u ≤ t·f for the terminal prime t ≥ 13. The [induction](ArnicaDescent.lean) combines these two inequalities, using C(t) ≥ 1 and 1+d ≤ 2^d. It yields e ≤ t^(2^(C(e)−1)). Finally C(e) ≤ K.

The forest construction follows @tctx’s reachability argument in Left to Solve PR #72340. The modules identify earlier arguments adapted from FiveBinarySeedForest, FiveBinaryForestLeaves, FiveBinaryLeafSeries, FiveBinaryForestDensity, FiveBinaryDisjointForests, FiveBinaryDyadicLeaves and FiveBinaryEveryQuotient.

## Verification

[check.py](check.py) independently checks 98,304 sets of candidate leaf exponents, 1,470 nested quotient gaps, 263 disjoint forest and balance examples and 43,680 triples of descent costs. These [exact arithmetic tests](independent.log) illustrate the inequalities. They claim no example of Data.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 13 modules and 47 matching named axiom reports. The [kernel replay](kernel.log) checked all 130 declarations, including 118 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md) and [Armeria](../2026-12-27-armeria/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ArmeriaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
