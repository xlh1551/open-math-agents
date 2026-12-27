# Bounds for every odd cost and a finite search at cost two

[Asclepias](../2026-12-27-asclepias/README.md) gives a local test at a single prime index p for either of the two supports S. [Astrantia](../2026-12-27-astrantia/README.md) proves that the odd cost of every passing set T is at least two. This package gives bounds that hold for **all** such costs.

There are two different levels of verification here.

* **Lean** proves the product estimate, the interval for the index, the cutoff inequalities and the necessary conditions at cost two.
* **Python** checks a proposed elimination of cost two. Two implementations finish with no surviving configurations. The full search and its link to the hypotheses still need formalization. In particular this package contains no Lean proof of a general lower bound of three.

## The product estimate

For any set W of ordinary vertices let X(W) = ∏_{q ∈ W}(q+1) and R(W) = ∏_{q ∈ W} q/(q+1). Take a passing set T and put

* C = ∑_{s ∈ S} ν_s(X(T)), the odd cost,
* M = ∏_{s ∈ S} s^ν_s(X(T)), the part of X(T) supported on S,
* j = ν₂(X(T)).

The key [product bound](AubrietaProduct.lean) is **R(T) ≥ (2/3)·(10/11)^C**.

To see why this is possible, call q a child of r when q divides r+1. The [balance equation](AubrietaGraph.lean) ensures that each ordinary child has at most one parent. In any W ⊆ T select one child for each vertex with children in W. No two selections can coincide. Set y(r) = (r−1)/(r+1). Since 2q ≤ r+1, we have y(r)·q/(q−1) ≥ 1, with equality when 2q = r+1. Factor each term of R(W) as y(q)·q/(q−1). Pairing each selected child with its parent gives

**R(W) ≥ ∏_{q a leaf of W} y(q).**

[Weight](AubrietaWeight.lean) proves this without a bound on the size of W. In the full forest, a leaf with an odd charge has q+1 ≥ 22 and contributes at least 10/11. There are at most C such leaves. The other leaves have q+1 = 2^v with distinct odd v ≥ 3. The sum of their deficits 2/(q+1) is at most 1/3, so their product is at least 2/3.

## The range of p and the cutoff test

[Price](AubrietaPrice.lean) gives 11^C ≤ M ≤ 79^C and R(T) = (2^p+1)/(3·M·2^j). Combining this with the product estimate and parity, [Power](AubrietaPower.lean) proves

**2·10^C·2^j ≤ 2^p < 3·M·2^j**, hence **3C+1 ≤ d = p−j ≤ 7C**.

For odd b ≥ 3, keep the vertices D below 2^b. Let c be their odd cost and h count s ∈ D that do not divide X(D). In the remaining forest, at most C−c leaves carry an odd charge. Each uncharged leaf with a child below the cutoff uses a different one of the h available children. The other leaves have distinct Mersenne exponents above b. [Leaves](AubrietaLeaves.lean), [Count](AubrietaCount.lean) and [Bound](AubrietaBound.lean) therefore give

**1−L ≤ R(T ∖ D) ≤ 1**, where **L = 2((h+C−c)/(2^b+1) + 1/(3·2^b))**.

Write H = 1+2^(−31) and x = 2^d/(3M). The [finite test](AubrietaWindow.lean) requires x < R(D), R(D)·(1−L) ≤ Hx and X(D) ∣ 2^(b·|D|)·M·∏_{q ∈ D}q. These inequalities use p ≥ 31 and hold simultaneously at every odd cutoff.

## The cost-two case in Lean

The required root r ≡ 3 modulo 8 has z ∣ r+1 for some z ∈ S with z ≡ 2 modulo 3. At C = 2, [Pair](AubrietaPair.lean) writes M = zw for w ∈ S, allowing z = w. We have r > 6p. While r is outside D, cancellation gives the stronger divisibility condition

**X(D) ∣ 2^(b·|D|)·w·∏_{q ∈ D}q.**

Here [aub_cancel](AubrietaPair.lean) only requires the root to be outside D, along with membership, divisibility and the specified factorization of M. In particular 2^b ≤ 6p suffices. [aub_two](AubrietaComplete.lean) proves **8 ≤ d ≤ 13** and carries the same z, w and d through every cutoff. If `FiveNoFive.Data n S` holds, e = ν₂(n) ≥ 17 and the original binary forest has cost at most two, [aub_complete](AubrietaComplete.lean) gives these restrictions at p = e.

## Computational evidence for excluding cost two

[check.py](check.py) contains two exact searches. Both start below the smallest possible ordinary prime and grow the small set across successive intervals [B, 2B), with B a power of two. Until the designated root enters, reserve the factor z for it. The available odd factors are the unused children and w if that charge has not yet been used.

For q in the next interval every odd prime factor of q+1 is smaller than B. Indeed it is at most (q+1)/2 ≤ B, and B is a power of two. The divisibility after reserving z implies that the ordinary successors in the interval use disjoint subsets of the available factors. For each subset with product u there is at most one possible power of two with B < 2^a·u ≤ 2B. The search tries every disjoint collection, including the empty one.

A first appearance of the designated root is checked separately before extending a row. It requires r+1 = 4zu for an available product u. The only possibility satisfying the primality, residue and order checks is **r = 1627, p = 271, z = 11, w = 19**. The integer 115417966565804897 divides (2^271+1)/3, is 2 modulo 3 and is coprime to both supports and 2. This violates the [divisor test](../2026-12-27-asclepias/AsclepiasReject.lean). The witness comes from FiveSuccessorTransferIndices110.

The first implementation keeps the full small set and uses rational arithmetic. It also matches an enumeration from scratch at b = 7, 9, 11 and 13. The second stores unused factors and the accumulated exponent of two, with integer comparisons. It fixes d = ⌊log₂(3zw)⌋ because R(T) ≥ 200/363 > H/2. The first implementation tries all six possible d. Their counts agree at every odd b from 5 onward.

| Cutoff exponent b | Support containing 41 | Support containing 53 |
| --- | ---: | ---: |
| 7 | 88 | 73 |
| 9 | 70 | 67 |
| 27 | 11 | 7 |
| 33 | 4 | 0 |
| 35 | 1 | 0 |
| 37 | 0 | 0 |

The [log](independent.log) records the intermediate counts and the root check. Rows can branch when new vertices enter. The zero count at 37 is a finite computational result for this search. Costs above two and the full Erdős 1052 problem remain open.

## Verification

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 11 modules and 43 matching named axiom reports. The [kernel replay](kernel.log) checked all 104 declarations, including 95 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md) and [Astrantia](../2026-12-27-astrantia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AstrantiaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
