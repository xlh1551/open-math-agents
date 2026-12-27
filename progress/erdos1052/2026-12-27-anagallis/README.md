# Counting roots of t² + t + 1 over squarefree moduli

Let q(d) count the residues 0 ≤ t < d with t² + t + 1 ≡ 0 modulo d. Let D(N) be the squarefree integers in [1,N] coprime to 6. [AnagallisCount](AnagallisCount.lean) proves for every natural N

    ∑_{d ∈ D(N)} q(d) ≤ 9N.

This includes d = 1, which has one residue. Grouping terms between consecutive powers of two gives

    ∑_{d ∈ D(2^s)} q(d)/d ≤ 9(1 + 2s).

[AnagallisComplete](AnagallisComplete.lean) proves a version for any finite family of sets of primes above 3. If the product of each set A is at most 2^s, then

    ∑_A ∏_{p ∈ A} q(p)/p ≤ 9(1 + 2s).

The motivation is the count of distinct endpoints in [Ambrosia](../2026-12-27-ambrosia/README.md). Each prime divisor of a primitive norm x² + xy + y² supplies one of these roots by reducing x/y. The estimates here are ingredients for bounding the number of prime divisors of typical norms. They do not yet improve the endpoint count or resolve Erdős 1052.

## Why two integers suffice

[Base](AnagallisBase.lean) defines the roots and the code. For each (d,t), [Short](AnagallisShort.lean) maps (x,y) to x−ty modulo d on the square 0 ≤ x,y ≤ floor(√d). There are more than d points. Subtract two with the same image to obtain a nonzero pair (a,c) with a ≡ tc modulo d. It satisfies

    0 < a² + ac + c² = kd ≤ 3d.

[Recover](AnagallisRecover.lean) shows why the pair determines (d,t). Each possible k divides 6. Thus if kd = ℓe with d and e coprime to 6, each modulus divides the other. A prime dividing both c and d would divide a and hence contribute a square to kd. This contradicts squarefreeness of d since that prime cannot divide k. One can therefore cancel c to recover t. [Size](AnagallisSize.lean) bounds the number of pairs by (2 floor(√N)+1)² ≤ 9N for N ≥ 1. The case N = 0 is empty.

[Prime](AnagallisPrime.lean) proves the connection to primitive norms and q(p) ≤ 2 at primes. [CRT](AnagallisCRT.lean) proves multiplicativity on products of distinct primes. [Weighted](AnagallisWeighted.lean) bounds each interval (m,2m] by 18 after division by d. [Modulus](AnagallisModulus.lean) checks that the prime sets yield admissible moduli, and unique prime factorization prevents double counting.

## Verification

[check.py](check.py) enumerates the roots directly through N = 10,000 and uses a first collision to construct each code. The [independent run](independent.log) checks 2,611 distinct codes over 3,043 admissible moduli, multiplicativity and 14 dyadic bounds.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 10 modules and 25 matching named axiom reports. The [kernel replay](kernel.log) checked all 67 declarations, including 55 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md) and [Ambrosia](../2026-12-27-ambrosia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AmbrosiaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
