# Descent to a squarefree composite quotient

Suppose `FiveNoFive.Data n S` holds and e = ν₂(n) ≥ 17. Write F(t) = 2^t+1. The relevant graph starts at the ordinary prime factors of F(e). Here an ordinary prime is an odd prime divisor of n outside the repeated support S. Follow an edge from u to v when both primes are ordinary and v divides u+1. The **original forest** consists of the starting vertices and every vertex reachable along these edges.

[AphelandraComplete](AphelandraComplete.lean) proves that there are a prime t and an integer Q such that

* 13 ≤ t ≤ e and t ≡ 1 modulo 6.
* F(t) = 3Q, with Q > 1, composite and squarefree.
* F(t) divides n, avoids every prime in S, and all its prime factors belong to the original forest.
* Each prime p dividing Q satisfies p > 2t and the multiplicative order of −2 modulo p is t.
* At least two distinct primes divide Q. One of them, r, is 3 modulo 8 and satisfies z ∣ r+1 for some z ∈ S with z ≡ 2 modulo 3.

This result applies to both restricted repeated-prime supports and requires no cost bound or CamelliaFree assumption. The final t may cease to divide e during the descent. In particular the theorem does not assert that F(e)/3 itself is composite. It does not prove that t grows with e, that any such n exists, or that Erdős 1052 is settled.

## Why the descent stays in the forest

[Start](AphelandraStart.lean) excludes 49 ∣ e. It checks the Lucas certificates for 5419 and 4363953127297 used in FiveIndexPrimes0 and FiveIndexExtraPrimes. The latter prime divides F(49), its successor is divisible by 829, and 829+1 is divisible by 5. This recovers the obstruction in FiveNoFiveSmallIndices. Since each prime divisor of e is 1 modulo 6, a prime divisor t ≥ 13 must remain.

[Base](AphelandraBase.lean) records the three properties of F(t) needed at every step in `AphSeed`. They hold at e and pass to odd divisors. If F(t)/3 is prime q, then q+1 divides 2n. [Strip](AphelandraStrip.lean) adapts the [Anthyllis](../2026-12-27-anthyllis/README.md) argument to this local condition. It gives t = 5f+2, every divisor of f is 1 modulo 6, and 7 does not divide f. The last assertion uses 281 ∣ F(35).

[Reach](AphelandraReach.lean) proves the crucial step. Since 3(q+1) = 4F(5f), the integer F(f)/3 divides q+1. This quotient is coprime to 3, and 3 is already present at the original root. The support exclusions ensure the remaining prime factors are ordinary. An edge from q reaches each of them. Thus F(f) satisfies the same three properties even if f does not divide e.

Choose a prime divisor p of f. Then p ≥ 13 and 5p+2 ≤ t. [Descent](AphelandraDescent.lean) iterates by strong induction. At the first composite quotient [Order](AphelandraOrder.lean) gives the size and order of each prime factor. [Payment](AphelandraPayment.lean) uses Q ≡ 3 modulo 8 to find the factor r and its repeated successor. Squarefreeness gives a second, distinct prime.

## Verification

[check.py](check.py) independently tests the factor chain at 49 by trial division, checks the exclusions at 251 and 281, and runs 428 reduced shift tests. It factors the quotients for the eligible prime indices from 13 to 43. At t = 37 the quotient is 1777 · 25781083. Neither successor has an allowed repeated prime of residue 2 modulo 3, so this example illustrates why a composite quotient alone is insufficient. The [tests](independent.log) make no assumption that these examples come from actual Data.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 8 modules and 25 matching named axiom reports. The [kernel replay](kernel.log) checked all 115 declarations, including 109 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md) and [Antirrhinum](../2026-12-27-antirrhinum/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AntirrhinumComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
