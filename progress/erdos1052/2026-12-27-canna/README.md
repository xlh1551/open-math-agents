# A bound on the divisor count after removing a multiplier

Assume `FiveNoFive.Data n S`, with S equal to {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. Write e = ν₂(n), and let K count all factors from S with multiplicity in the product of q+1 over the ordinary binary forest. Write τ(m) for the number of positive divisors of m.

For every factorization e = bE and every natural d with b ≥ 8d+7, [cnn_complete](CannaComplete.lean) proves

**τ(E) ≤ K + 1 and d·(τ(E)−1) ≤ K + 16d⁷.**

The first inequality already applies at b ≥ 7 by taking d = 0. The second is useful when d is large and the added term is small compared with K. Both apply to all divisors of E together. They do not by themselves bound K or settle Erdős 1052.

## Attaching one factor

For each divisor i > 1 of E, take the product F of the primes of 2^e + 1 at which (−2)^b has order i. By [Cananga](../2026-12-27-cananga/README.md), the product over all such i divides U(e) = (2^e + 1)/3. The initial seed ensures squarefreeness and the divisibility conditions used to separate the ordinary forests.

Let k = b·φ(i). By [Candytuft](../2026-12-27-candytuft/README.md) there is an odd t ≥ b such that for Y = 2^t the quotient Q = F/2^k satisfies one of two bounds. In both cases the forest V of F has positive odd cost.

* If 1 < Q ≤ 1 + 2/Y, we have Q ≤ 9/8. [The upper case](CannaPaid.lean) applies the earlier [Bartonia](../2026-12-27-bartonia/README.md) result.
* If 1−1/Y < Q < 1−16/(21Y), suppose the cost were zero. The product R(V) = ∏_{q ∈ V} q/(q+1) would equal F/2^j for an integer j. Both Q and R(V) lie in (1/2,1], which forces j = k. Now R(V) > 1−1/Y gives q+1 > Y throughout V. All terminal primes would have q+1 = 2^v for odd v > t. The [terminal weight bound](../2026-12-27-arnica/README.md) would give 1−R(V) ≤ 16/(21Y), contradicting the strict upper bound on Q. See [the lower case](CannaFree.lean).

## Counting low-cost factors

Suppose the cost is less than d. The [balance identity](CannaDeficit.lean) gives R(V) = F/(2^j M), where M is odd and 1 < M ≤ 79^d. In particular 4M ≤ Y. Since F ≤ 2^j M and F/2^k > 1−1/Y, [integer rounding](CannaRound.lean) gives 2^k + 2^j ≤ 2^j M. When k > j, the key point is that 2^(k−j) is even, so any overshoot of M is by at least one. Using Q ≤ 1+2/Y now gives

**1−R(V) ≥ 1/(11·79^d).**

[Calluna](../2026-12-27-calluna/README.md) then guarantees a mark in V, and disjointness makes that mark new. Hence [one step](CannaStep.lean) increases the odd cost by at least one and the odd cost plus d times the number of marks by at least d. [Induction over the divisors](CannaSum.lean) adds these increments without counting a mark twice. Finally there are at most (8d+8)d⁵ marks, so their weighted contribution is at most 16d⁷.

The [independent checks](check.py) sample the two intervals, test all 5988 choices of odd payment with positive cost below d for d from 2 to 9 across the two sets, counting each set and d separately, and verify the [aggregation arithmetic](independent.log) on small sequences.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 7 modules and 14 matching named axiom reports. The [kernel replay](kernel.log) checked all 35 declarations, including 35 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md) and [Candytuft](../2026-12-27-candytuft/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CandytuftComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
