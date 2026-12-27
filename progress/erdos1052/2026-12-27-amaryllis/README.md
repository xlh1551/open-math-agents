# A simultaneous bound for a family of shifts

Theorem [amy_uniform](AmaryllisComplete.lean) shows that **at least 93/800 of a square grid avoids every prime-height condition below**. The period is chosen once, before the grid size and number of shifts are specified.

Fix any natural B ≥ 2⁶⁴. There exists an odd R ≥ B such that every prime through B divides M = 16R and the following holds for all natural r ≥ 1000R and N ≥ 2^(64r). On the integer grid 0 ≤ i,j < N set

    E(i,j) = (Mi)² + Mi(Mj+1) + (Mj+1)².

Keep the shifts δ = 16u + 13 indexed by 0 ≤ u < floor(17r/2) with gcd(R,4u+3) = 1. A grid point is bad if for at least one kept shift

    E(i,j) = 4h + δ   for a prime h > 2^(31r).

Then the union of bad points satisfies **800 |bad| ≤ 707 N²**. The count is for ordered grid points. Passing to distinct endpoints, imposing coprimality of the coordinates and proving the height statement require further work. Erdős 1052 remains open.

## Why the shift dependence is affordable

Write ρ(M) = ∏_{p | M}(1−1/p) over distinct prime divisors. At each positive δ define F(δ) = ρ(M)/ρ(Mδ). [Factor](AmaryllisFactor.lean) expresses F as a product over the prime factors of δ absent from M. [Offset](AmaryllisOffset.lean) applies [Alyssum](../2026-12-27-alyssum/README.md) to give

    20 r ρ(M) |bad at δ| ≤ (101/100) N² F(δ).

[Point](AmaryllisPoint.lean), [Column](AmaryllisColumn.lean) and [Mean](AmaryllisMean.lean) show ∑_{n=1}^X (F(n)−1) ≤ 4X/B by strong induction. An occurrence of a prime p outside M costs at most 2F(n/p)/p. Summing over its multiples reduces the problem to a shorter interval and a reciprocal-square tail.

[Odd](AmaryllisOdd.lean) and [Period](AmaryllisPeriod.lean) construct R with Bρ(M) ≥ 10000. They compare a product over prime divisors of R with a telescoping product over odd integers. [Kept](AmaryllisKept.lean) counts the allowed indices using the quotient of u by R and the residue of 4u+3 modulo R. [Total](AmaryllisTotal.lean) combines the count and the mean to bound the sum of F over kept shifts by (35/2)rρ(M). The union estimate follows since (101/100)(35/2)/20 = 707/800.

## Verification

[check.py](check.py) tests the correction identity and mean bound at 65,536 smaller parameters, 362 cases for the residue counts, and the exact coefficient arithmetic. These [finite checks](independent.log) exercise individual estimates. The uniform result at the stated thresholds is proved in Lean.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 10 modules and 28 matching named axiom reports. The [kernel replay](kernel.log) checked all 79 declarations, including 72 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md) and [Alyssum](../2026-12-27-alyssum/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AlyssumComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
