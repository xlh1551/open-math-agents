import Ziziphus53Split

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

variable {K R e x y : ℕ} {O F : Finset ℕ}
    {rows : List MyxRow} {zs : List ℕ} {r : ℚ}

/-- The old suffix already includes a factor no greater than one. Keeping
that numerical slack allows the same table at any new reserve. -/
theorem zzp_price (ok : zzpPossible K R O rows e r F) :
    0 ≤ r ∧ nrxU false tmxH50.1 < r ∧
      r * (nerSuffix 58000 rows e * nrxPart R^K) ≤ nrxU false tmxH50.1 * (1+1/2^500) := by
  obtain ⟨_, tests, _, _, X, Y, used, dis, pend, _, spent, ratio⟩ := ok
  have budget := zzp_budget tests used dis spent
  obtain ⟨_, strict, upper⟩ := tests
  have prod : arnRatio (nrxPrefix O 58000) = arnRatio Y * arnRatio X := by
    rw [←used]
    exact prod_union dis
  have rem : 55 - (∑ p ∈ nrxPrefix O 58000, branchCost p) - K =
      e - (∑ p ∈ X, branchCost p) := by
    rw [←used, sum_union dis]
    omega
  rw [prod] at strict
  rw [prod, rem, mul_assoc, ←mul_assoc (arnRatio X)] at upper
  rw [ratio]
  have nn : 0 ≤ arnRatio Y := prod_nonneg fun _ _ => by positivity
  have nnx : 0 ≤ arnRatio X := prod_nonneg fun _ _ => by positivity
  have weak : nrxFar ≤ 1 := by decide +kernel
  have cut : nerSuffix 58000 rows e ≤ arnRatio X *
      nrxPart 58000^(e - ∑ p ∈ X, branchCost p) :=
    (ner_suffix 58000 pend budget).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg (ner_part _) _) weak) nnx)
  exact ⟨nn, strict.trans_le (mul_le_of_le_one_right nn (arn_upper X)),
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cut
      (pow_nonneg (ner_part R) K)) nn).trans upper⟩

def zzpCut (K R x y : ℕ) (zs : List ℕ) (e : ℕ) : Bool :=
  let a := nmxNum false tmxH50.1
  let d := nmxDen false tmxH50.1
  Bool.not ((y*a).blt (x*d)) ||
    (y*(nmxScale*(R+1)^K)*(a*(2^500+1))).blt (x*(nmxCell zs e*R^K)*(d*2^500))

theorem zzp_cut (table : nmxTable 58000 rows zs = true)
    (ok : zzpPossible K R O rows e r F) (price : gerRep x y r) :
    zzpCut K R x y zs e = false := by
  obtain ⟨nn, strict, upper⟩ := zzp_price ok
  have small : e ≤ 50 := ok.2.2.2.1.trans (by decide)
  have suffix := mul_le_mul_of_nonneg_right (nmx_bound table small) (pow_nonneg (ner_part R) K)
  have bound := (mul_le_mul_of_nonneg_left suffix nn).trans upper
  have target := nmx_target false tmxH50.1
  have far := ger_pow (nmx_part R) K
  have cmp := ger_cmp (ger_mul price (ger_mul (nmx_val zs e) far)) (ger_mul target nmx_delta) bound
  simp only [zzpCut, nmx_strict target price strict, Bool.not_true, Bool.false_or, cmp]

#print axioms zzp_price
#print axioms zzp_cut

end FiveSeedForest
