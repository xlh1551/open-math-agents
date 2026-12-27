# Logarithmic height savings on separated blocks

[AmbrosiaComplete](AmbrosiaComplete.lean) combines the endpoint count of [Allium](../2026-12-27-alliumnorm/README.md) with a logarithmic saving throughout each block. All logarithms below mean the integer part of the base-two logarithm.

## The result

Fix any natural lower cutoff B, block length parameter L and prime cutoff N. There are positive C and a threshold H₀ such that for every H ≥ H₀ we can choose a finite set W of endpoints satisfying

    H ≤ C |W| (log₂ H + 1).

Any two endpoints differ by more than L. For each E in W we have B+L < E ≤ H, E ≡ 1 modulo 16 and E ≡ 1 modulo 4p for every prime p ≤ N. Every prime factor of E exceeds N and is 1 modulo 6. Each prime h ≡ 1 modulo 4 with 4h ≤ E+1 satisfies

    128h + 33 log₂ E + 32L ≤ 32E.

This endpoint statement is unconditional. The factor restrictions apply to the top E of the block.

**Conditional height bound.** Suppose `FiveNoFive.Data n S` and `CamelliaFree n S d` hold. For e = ν₂(n) and h = `bayHeight d`, if E−L ≤ e ≤ E at one of these endpoints, [amb_blocks](AmbrosiaComplete.lean) gives

    128h + 33 log₂ e ≤ 32e,     hence     4h + log₂ e ≤ e.

The same W works for every admissible width. The theorem does not assert that a number satisfying the hypotheses exists in any block. Positive density, universal height and cost bounds, and Erdős 1052 remain open.

## Proof outline

1. Choose a fixed odd period R using [Amaryllis](../2026-12-27-amaryllis/README.md). With M = 16R, use the norm Q(x,y) = x²+xy+y² at (Mi,Mj+1). [Scale](AmbrosiaScale.lean) chooses r from the grid side J so that 1000R ≤ r, 2^(64r) ≤ J and log₂ H ≤ 131r.
2. [Base](AmbrosiaBase.lean) and [Count](AmbrosiaCount.lean) keep primitive pairs with i > 2^(31r), both indices below J, and no forbidden shifted prime height. At most 707/800 of the square is lost to the union of shifts. After all exclusions at least J²/20 pairs remain.
3. [Gap](AmbrosiaGap.lean) proves that a prime violating the endpoint inequality would exceed 2^(31r) and would give E = 4h + 16u + 13 for u < floor(17r/2). The period forces gcd(R,4u+3) = 1. This precise shift was already excluded. For the conditional height bound, a putative violation forces h close enough to e/4 for the earlier phase theorem to imply h ≡ 1 modulo 4.
4. [Values](AmbrosiaValues.lean) applies the equal-norm pair estimate from Allium to the remaining pairs. It obtains the count of distinct endpoints with C = (64P)² · 20² · 49 · (16P)² for P = 2R, independent of H. [Complete](AmbrosiaComplete.lean) applies the height estimate between E−L and E.

## Verification

[check.py](check.py) checks 5,000 boundary cases and runs the filter on a reduced grid with R = 15, J = 72 and L = 3. The [independent run](independent.log) found 1,087 distinct surviving norms and checked 7,032 near-height candidates for compositeness across their blocks. This small example tests the filtering logic outside the asymptotic size regime. The general proof is in Lean.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 14 matching named axiom reports. The [kernel replay](kernel.log) checked all 52 declarations, including 51 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md) and [Amaryllis](../2026-12-27-amaryllis/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AmaryllisComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
