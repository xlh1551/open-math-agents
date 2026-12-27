# A finite test at a single prime index

Write e = ν₂(n), and let S be {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. Suppose `FiveNoFive.Data n S` holds and e ≥ 17. Let K count the factors in S, with multiplicities, in the product of q+1 over the original binary forest of n.

[asc_complete](AsclepiasComplete.lean) produces a prime 13 ≤ p ≤ e and a finite set T passing a test that uses **only S and p**. For this p the passing set is unique. If z is the cost of T, the theorem gives

**1 ≤ z ≤ K and e ≤ p^(2^(K−z)).**

This retains the entire cost of the final forest in the descent of [Arnica](../2026-12-27-arnica/README.md). For example, z = K forces p = e. In particular [asc_one](AsclepiasComplete.lean) proves that when K ≤ 1, e itself is prime and has a passing set of cost one. The test supplies a necessary condition for the original problem. A passing set alone would not give a unitary perfect number.

## The local test

Set U = (2^p+1)/3. The [definition](AsclepiasLocal.lean) requires p prime, p ≥ 13 and p ≡ 1 modulo 6. The number U must be squarefree, composite, greater than 1 and coprime to every element of S ∪ {2}. Take the pool of primes from 7 through U that are 1 modulo 3 and outside S. For a subset T of this pool put

* X = ∏_{r ∈ T} (r+1).
* z = ∑_{s ∈ S} ν_s(X).
* P = ∏_{s ∈ S ∪ {2}} s^ν_s(X).

The balance equation is **U·X = P·∏_{r ∈ T} r**. Every root r in T dividing U must exceed 2p. At least one root must be 3 modulo 8 and have a successor divisible by some s ∈ S that is 2 modulo 3.

The definition uses a finite powerset and has a decision procedure. [asc_forest](AsclepiasForest.lean) shows why enumeration of the powerset can be avoided. Each prime outside S ∪ {2} dividing U or a successor must belong to T by the balance equation. Conversely, every member of T either divides U or divides a larger vertex plus one. Ascending through these larger vertices must stop at a root. Hence T is exactly the set reachable from U in the fixed pool. The candidate set has cardinality at most one. [Reject](AsclepiasReject.lean) gives tests for incompatible prime factors and for composite divisors that are 2 modulo 3 and avoid the base primes.

## From local estimates to bounds on e

[Data](AsclepiasData.lean) and [Link](AsclepiasLink.lean) show that the forest of the final prime in the descent passes this test. [Descent](AsclepiasDescent.lean) carries the final cost z through each change of index. For an intermediate index of cost x the exponent used is 2^(x−z), starting at 1 at the final index. Divisor steps with cost increase d use 1+d ≤ 2^d. A prime quotient step increases the cost by at least one and uses 2^(x−z)+1 ≤ 2^(x+1−z).

[asc_escape and asc_uniform](AsclepiasComplete.lean) translate this into a conditional bound. If every passing set at every p for S satisfies p ≤ B^(2^z), then e ≤ B^(2^K). Indeed 2^z · 2^(K−z) = 2^K. With a cost cap K ≤ A and B positive, [asc_capped](AsclepiasComplete.lean) needs the local estimate only for z ≤ A and gives e ≤ B^(2^A). Without any cap, [asc_exclude](AsclepiasComplete.lean) shows that excluding the candidates through an index B forces e > B whenever e ≥ 17.

The local estimate, a uniform bound on K and the exclusion of candidates for unbounded p all remain open. This is a reduction for two supports in Erdős 1052.

## Verification

[check.py](check.py) checks a divisibility chain for each of the 17 eligible prime indices through 163, for both supports. The chains use witnesses from FiveNoFiveIndices, FiveNoFiveStops2, FiveNoFiveComplementIndices and FiveNoFiveSmallIndices. For instance, 1753 divides U at p = 73. Then 877 divides 1754, 439 divides 878 and 5 divides 440. Closure forces the first three vertices and the last divisor contradicts the pool condition. The script checks 30 Lucas certificates and 171,700 triples of costs. These [finite checks](independent.log) run in Python, separately from the Lean theorems.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 7 modules and 32 matching named axiom reports. The [kernel replay](kernel.log) checked all 62 declarations, including 57 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md) and [Arnica](../2026-12-27-arnica/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ArnicaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
