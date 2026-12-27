# Bounding the number of pairs with many congruence hits

Fix M, r and J. Let S consist of the primes between 8192 and 2^(2r) that do not divide M. For each pair (i,j) in [1,J]², count the pairs (p,t) for which p ∈ S, t is a root of t²+t+1 modulo p and

    Mi ≡ t(Mj+1) mod p.

Write Z(i,j) for this count and T = floor(log₂ r). If T ≥ 2^21 and J ≥ 2^(64r), [AnemoneComplete](AnemoneComplete.lean) proves

    40 · #{(i,j) ∈ [1,J]² with Z(i,j) > 95T/128} ≤ J².

[Ambrosia](../2026-12-27-ambrosia/README.md) retains at least J²/20 pairs in its construction. This new estimate allows removal of every pair above the threshold and still leaves at least J²/40. Translating this to a count of distinct endpoints requires bounding the number of representations of one norm. Erdős 1052 remains open.

## The second moment

Fix j. For each p and t, [Hits](AnemoneHits.lean) gives a count within one of J/p. For two different primes p and q the simultaneous count is at most J/(pq)+1 by the Chinese remainder theorem. [Incidence](AnemoneIncidence.lean) counts hits with multiplicity. In particular, when p divides both coordinates, the two roots can contribute at the same i.

Let λ(p) count the roots modulo p divided by p and put μ = ∑ λ(p). [Moments](AnemoneMoments.lean) bounds each centered cross term by 8 for distinct primes, and by 2Jλ(p)+8 on the diagonal. Thus [Variance](AnemoneVariance.lean) gives

    ∑_{1 ≤ i ≤ J} (Z(i,j) − μ)² ≤ 2Jμ + 8|S|².

By [Andromeda](../2026-12-27-andromeda/README.md), μ ≤ 47T/64. Since |S|² ≤ J, the last bound is at most 3JT. Each index above the cutoff contributes at least (T/128)². The [Chebyshev estimate](AnemoneChebyshev.lean) therefore gives at most J/40 such indices per row. Summing over j proves the result.

## Verification

[check.py](check.py) compares direct residue tests and progressions, checks pairwise intersections and evaluates the centered moment exactly. The [24 reduced tests](independent.log) include an empty interval, primes dividing M, an empty prime set and a row where two roots contribute together. The script checks the threshold arithmetic separately from the reduced tests.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 21 matching named axiom reports. The [kernel replay](kernel.log) checked all 39 declarations, including 34 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md) and [Andromeda](../2026-12-27-andromeda/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AndromedaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
