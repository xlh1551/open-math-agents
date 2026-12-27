# A two-dimensional upper bound for prime heights

[AlnusComplete](AlnusComplete.lean) bounds the number of grid points for which a shifted norm gives a prime. Write

    Q(x,y) = x² + xy + y²
    E(i,j) = Q(Mi,Mj+1)
    λ(p) = (p−3)/p²
    G = ∑_{A∈D} ∏_{p∈A} λ(p).

Here M, δ, N and r are natural numbers. D is a finite family of finite sets of primes. Every prime used exceeds 3 and divides neither M nor δ. For every A, B in D the union has at most r elements and its product is at most N.

Take any subset W of the integer grid 0 ≤ i,j < N. Suppose at each point of W we have E(i,j) = 4h + δ for some prime h larger than every prime used in D. Then `aln_prime_sieve` gives

    |W| G² ≤ N² G + 3 N · 2^r · |D|².

More generally, `aln_sieve` needs only that E(i,j) avoids δ modulo every prime used. The upper bound counts ordered pairs, including repeated norm values. It gives a way to discard prime heights near a proposed endpoint. A useful saving still requires enough total mass G relative to the error, followed by an estimate over the shifts δ. This result alone leaves Erdős 1052 open.

## Proof

1. [Conic](AlnusConic.lean) starts with one point on the nonzero norm level over each prime field. Lines through that point give distinct second intersections after discarding at most three slopes. [Affine](AlnusAffine.lean) pulls back exactly p−3 of these points to residue pairs for the grid.
2. [Weight](AlnusWeight.lean) subtracts the indicator of these pairs from λ(p). [Moments](AlnusMoments.lean) proves mean zero, mean square λ(1−λ) and mean absolute value 2λ(1−λ) over a complete period.
3. [Product](AlnusProduct.lean) multiplies the weights indexed by each A. [CRT](AlnusCRT.lean) factors a complete sum over the product of the primes in A ∪ B. An unpaired prime makes that sum vanish when A and B differ.
4. [Box](AlnusBox.lean), [Tail](AlnusTail.lean) and [Correlation](AlnusCorrelation.lean) bound the incomplete boundary by 3N times 2 raised to the size of the union. [Receiver](AlnusReceiver.lean) sums the correlations and uses the fact that the sum of weights is exactly G on W.

## Verification

[check.py](check.py) counts solutions directly for 5,940 small conics. On an 83 × 83 grid with M = 16 and δ = 13, the family of all subsets of {5,7} gives G = 1431/1225. The [independent run](independent.log) checks all 16 correlations, 4,594 surviving points and 481 points with a qualifying prime height using exact rational arithmetic.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 11 modules and 39 matching named axiom reports. The [kernel replay](kernel.log) checked all 86 declarations, including 68 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md) and [Allium](../2026-12-27-alliumnorm/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AlliumNormAdditive and its imports already available, use `PREBUILT=1 bash verify.sh`.
