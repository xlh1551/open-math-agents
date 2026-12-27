# A finite certificate for each doubling of the cutoff

The [previous package](../2026-12-27-aubrieta/README.md) derived bounds on all passing sets and presented two exact searches suggesting that odd cost two is impossible. This package gives a Lean proof that a cost-two candidate must follow the transitions used here. It checks **all transitions through cutoff 128**. The [arithmetic check](check.py) continues to 2^37.

**What remains to prove in Lean** is that the 121 rows at cutoff 128 have no surviving path. [aur_result](AuriniaComplete.lean) shows that an empty reachable layer would imply odd cost at least three. Its hypothesis is explicit.

## The starting rows

Take a set T passing the Asclepias test at a prime p for either support S, with odd cost two. Choose the required root r and a charge z ∈ S with r ≡ 3 modulo 8, z ≡ 2 modulo 3 and z ∣ r+1. Write the odd payment as zw, allowing w = z. Let j be the exponent of two in the product of all q+1 for q ∈ T and d = p−j.

[Base](AuriniaBase.lean) uses the lower bound 200/363 for the ratio R(T) = ∏ q/(q+1) to prove both

* 2^d < 3zw < 2^(d+1),
* 200·3zw·2^31 ≤ 363·2^d·(2^31+1).

[First](AuriniaFirst.lean) checks the resulting list of 20 distinct triples (z,w,d) for the two supports together.

## The information retained at a cutoff

Write B = 2^b, D = {q ∈ T | q < B}, and X(D) = ∏_{q ∈ D}(q+1). Before the chosen root r enters D, a [row](AuriniaState.lean) consists of (z,A,k). The set A consists of odd primes and k satisfies

**2^k · w · ∏_{q ∈ D} q = 2^d · ∏_{s ∈ A} s · X(D).**

At b = 1 we have D empty, A = {w} and k = d. The row omits T, p, r and the full history of the small vertices. The proof keeps them as witnesses. [Heads](AuriniaHeads.lean) shows that A contains every unused small vertex. It must also contain w if D has no odd charge.

Put N = 3z·∏_{s ∈ A} s. [Ratio](AuriniaRatio.lean) shows 2^k < N·R(T ∖ D) ≤ (1+2^(−31))·2^k. In particular 2^k < N. At every odd b ≥ 3 the [cutoff condition](AuriniaKeep.lean) also uses

**1 − 2((|A|+1)/(B+1) + 1/(3B)) ≤ R(T ∖ D).**

## Why a candidate cannot be lost

[Shell](AuriniaShell.lean) considers vertices in [B,2B). A new vertex and its child cannot both be in this interval. For each child s of q one has 2s ≤ q+1 ≤ 2B, and the odd prime s cannot equal B.

1. **The root enters.** [Cross](AuriniaCross.lean) proves r+1 = 4z·∏_{s ∈ L}s for some L ⊆ A. The factor 4 is exact because r ≡ 3 modulo 8. [Root](AuriniaRoot.lean) gives necessary tests on r. In particular p ∣ r−1, so if r−1 = at then one of a and t is a multiple of p. The corresponding power of −2 must be 1 modulo r. The split used for the test can be chosen freely. Lean also rules out r = 7296403 by the residue of the only possible large prime index. For r = 1627 the forced p = 271 is excluded in [Base](AuriniaBase.lean) by the divisor 115417966565804897.
2. **The root stays outside.** For each new q, [Extract](AuriniaExtract.lean) and [Advance](AuriniaAdvance.lean) give q+1 = 2^i·∏_{s ∈ L}s with L ⊆ A. The interval fixes i uniquely. [Screen](AuriniaScreen.lean) proves the necessary residue and Fermat tests at bases 2 and 3. They may retain extra choices. For a whole set Y of new vertices, [Step](AuriniaStep.lean) proves X(Y) = 2^a·∏_{s ∈ J}s for a uniquely determined J ⊆ A and a. The new row is (z,(A ∖ J) ∪ Y,k+a).

[Row](AuriniaRow.lean) combines these facts into a decidable condition on a row and a proposed list of successors. To pass, a row must exclude all root crossings and account for every surviving ordinary extension. [Complete](AuriniaComplete.lean) proves that reachability is preserved. The proof needs inclusion only, so permitting extra candidates is safe.

## Verification and remaining work

[Start](AuriniaStart.lean) and [Seven](AuriniaSeven.lean) use kernel reduction for the first six transitions. [aur_seven](AuriniaComplete.lean) puts every possible cost-two candidate in the resulting table.

| b | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rows | 20 | 20 | 34 | 46 | 53 | 108 | 121 |

The [independent check](check.py) compares each generated table for b = 2 through 7 with the Lean source. It generates the remaining layers twice, once by trial division and once with necessary modular tests for ordinary vertices. The [counts](independent.log) agree throughout. The largest layer has 317 rows at b = 20 and no row holds more than seven unused primes. The arithmetic search reports zero rows at b = 37. Its only root crossing with a possible prime order is (r,p) = (1627,271), already excluded by Lean. Counts here refer to the shorter representation and combine both supports.

If a later proof supplies `AurReach b ∅`, the conditional theorem [aur_complete](AuriniaComplete.lean) gives K ≥ 3 and e ≤ p^(2^(K−3)) for the original binary forest under `FiveNoFive.Data n S` and e = ν₂(n) ≥ 17. Unrestricted costs and the full Erdős 1052 problem remain open.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 17 modules and 56 matching named axiom reports. The [kernel replay](kernel.log) checked all 193 declarations, including 146 theorem declarations with no omitted proofs. The replay excluded one compiler-generated partial recursion helper, `FiveSeedForest.aurDigits._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md) and [Aubrieta](../2026-12-27-aubrieta/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AubrietaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
