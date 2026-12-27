# A quantitative bound on descent to a composite quotient

Suppose `FiveNoFive.Data n S` holds, with e = ν₂(n) ≥ 17. Write F(a) = 2^a+1. Let K count the prime factors from S in the product of q+1 over the original forest of F(e), with multiplicities. Let M count vertices q other than 3 in that forest with q+1 a power of two. Set L = K + M.

[arm_complete](ArmeriaComplete.lean) gives a prime t ≡ 1 modulo 6 with

**13 ≤ t ≤ e ≤ t^(2^(L−1)).**

The same t satisfies all conclusions of [Aphelandra](../2026-12-27-aphelandra/README.md). In particular, F(t) divides n and F(t)/3 is a squarefree composite. Its prime factors belong to the original forest. At least two are distinct, all exceed 2t and at least one is 3 modulo 8 with a successor divisible by a prime in S of residue 2 modulo 3.

[arm_beyond](ArmeriaComplete.lean) makes the consequence explicit. If L ≤ A and e > B^(2^(A−1)), some such composite quotient occurs at a prime index above B. This rules out a bounded set of final indices along any sequence with e unbounded and L bounded. The proof supplies no uniform upper bound on L or e and does not settle Erdős 1052.

## Proof

Let m(a) count the prime factors of F(a) other than 3, without multiplicities. [Rank](ArmeriaRank.lean) proves that a proper divisor b of an odd a with F(a) squarefree satisfies m(b) < m(a). Indeed F(b) is a proper divisor of F(a). Equal prime supports would force the squarefree numbers to be equal, and 3 occurs in both supports. Removing one prime from a at a time therefore gives a ≤ P^m(a) whenever each prime factor of a is at most P and P is positive.

[Peak](ArmeriaPeak.lean) starts at the largest prime divisor of e. At a prime index u with F(u) = 3q and q prime, [Step](ArmeriaStep.lean) writes u = 5f+2 and chooses the largest prime divisor a of f. The vertex q pays at 11, and its c ordinary children include all prime factors of F(f) except 3. Thus f ≤ a^c. If the descent from a ends at t with a ≤ t^(2^b), then

u ≤ f·t ≤ t^(c·2^b+1) ≤ t^(2^(c+b)).

[Descent](ArmeriaDescent.lean) keeps the finite set Y of these paying vertices. Their indices strictly decrease, so each vertex contributes its own child count exactly once. Write b for their total child count. The [Arctotis bound](../2026-12-27-arctotis/README.md) gives m(e) + b ≤ L because every prime factor of F(e) other than 3 is a root. Finally [Result](ArmeriaResult.lean) uses 1 ≤ m(e) ≤ 2^(m(e)−1) to bound the exponent m(e)·2^b by 2^(L−1).

## Verification

[check.py](check.py) verifies 21 proper-divisor comparisons for squarefree seeds through odd index 53, tests the exponent calculation on 139,965 sequences of root and child counts, and checks 827 instances of the largest-prime step. The [tests](independent.log) concern arithmetic implications only. They do not supply examples of Data.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 11 matching named axiom reports. The [kernel replay](kernel.log) checked all 33 declarations, including 33 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md) and [Arctotis](../2026-12-27-arctotis/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ArctotisComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
