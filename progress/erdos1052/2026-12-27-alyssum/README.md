# An explicit upper bound for a single shift

[Theorem aly_count](AlyssumComplete.lean) specializes the [two-dimensional sieve](../2026-12-27-alnus/README.md) to a family with a proved lower bound on its total weight. Write ρ(Z) = ∏_{p | Z} (1−1/p), with the product over distinct prime divisors.

Let M, δ, Z be positive integers, with M and δ both dividing Z. Assume that every prime through 2⁶⁴ divides Z. For any natural r and N ≥ 2^(64r), take W to be any subset of the grid 0 ≤ i,j < N where

    (Mi)² + Mi(Mj+1) + (Mj+1)² = 4h + δ

for some prime h > 2^(31r) at each point. Then

    20 r ρ(Z) |W| ≤ N² (1 + 3/2^r).

For fixed Z and r = floor((log₂ N)/64) ≥ 1, this bounds the number of such points by a constant depending on Z times N²/log N. The factor ρ(Z) can vary with δ. Summing over a growing set of shifts needs a separate argument. This is an upper bound on pairs with large prime heights and leaves Erdős 1052 open.

## Proof

[Base](AlyssumBase.lean) takes the sets of prime factors of all squarefree positive integers b ≤ D coprime to Z. Their contributions to G are products of (p−3)/p².

* [Free](AlyssumFree.lean) proves that removing the prime divisors of Z leaves at least ρ(Z) times the harmonic sum through D. The remaining integers are closed under taking divisors, so the sum over multiples of p costs at most a 1/p fraction.
* [Product](AlyssumProduct.lean) and [Loss](AlyssumLoss.lean) charge a full reciprocal for repeated factors and a 3/p fraction for the local density corrections. [Tail](AlyssumTail.lean) bounds a sum of reciprocal squares by telescoping. If Z contains every prime through B ≥ 4, [Mass](AlyssumMass.lean) gives G ≥ (1−4/B)ρ(Z) ∑_{n=1}^D 1/n.
* [Dyadic](AlyssumDyadic.lean) pairs the terms n and 3m−1−n for m ≤ n < 2m, gaining at least 2/3 per doubling. With D = 2^(31r) and B = 2⁶⁴, [Scale](AlyssumScale.lean) gives G ≥ 20rρ(Z) and G ≥ 1.
* The family has at most D members. The product of any two members' combined primes is at most D², so their union contains at most r primes. [Complete](AlyssumComplete.lean) bounds the error by 3N²/2^r, obtains |W|G² ≤ N²(G+3/2^r) and cancels G.

## Verification

[check.py](check.py) tests the general mass estimates at smaller cutoffs B, over 71,680 combinations of D, B and δ. It also checks 13 dyadic levels and 363 choices of scale and grid size with exact rational arithmetic. See the [results](independent.log).

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 9 modules and 37 matching named axiom reports. The [kernel replay](kernel.log) checked all 83 declarations, including 72 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md) and [Alnus](../2026-12-27-alnus/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AlnusComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
