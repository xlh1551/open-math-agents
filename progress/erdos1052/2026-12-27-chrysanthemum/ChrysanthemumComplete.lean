import ChrysanthemumWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S W : Finset ℕ}

theorem chr_loss (b : Bool) (q : ℕ) : 1-2*((1:ℚ)/(q+1)) ≤ chrY b q := by
  have eq : 1-2*((1:ℚ)/(q+1)) = ((q:ℚ)-1)/(q+1) := by field_simp; ring
  rw [eq, chrY]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (chr_unit b q).2 _) (by positivity)

theorem chr_lambda : chrL true = 1251/1250 := by norm_num [chrL, chrNum]

theorem chr_seven : chrL true ^ 2 * chrY false 7 ≤ chrFactor true 7 := by
  have val : branchCost 7 = 3 := chr_val (k := 8) (by decide)
  have left : chrScale false 7 = 570724 := by decide
  have right : chrScale true 7 = 541876 := by decide
  norm_num [chrFactor, chr_lambda, val, chrY, chrC, left, right]

theorem chr_tail (res : q%6 = 1) (big : 8192 ≤ q+1) :
    (1:ℚ) ≤ chrFactor true q := by
  have hv : 1 ≤ branchCost q := by
    unfold branchCost
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)
  have rate : chrL true ≤ chrL true ^ branchCost q := by
    simpa only [pow_one] using pow_le_pow_right₀ (chr_rate true) hv
  have le : (8192:ℚ) ≤ q+1 := by exact_mod_cast big
  have y : 1-2*((1:ℚ)/8192) ≤ chrY true q :=
    le_trans (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8192) le])
      (chr_loss true q)
  apply le_trans _ (mul_le_mul rate y (by norm_num) (zero_le_one.trans ((chr_rate true).trans rate)))
  rw [chr_lambda]
  norm_num

theorem chr_binary (D : Data n S) :
    (∏ q ∈ arn_terminals (anchorForest n S), chrY false q) ≤ arnRatio (anchorForest n S) := by
  have one : chrL false = 1 := by norm_num [chrL, chrNum]
  simpa only [chrFactor, one, one_pow, one_mul] using chr_weight false D (chr_anchor n S)

theorem chr_complete (D : Data n S) (C : chrClosed n S W) :
    (∏ q ∈ arn_terminals (anchorForest n S), chrY false q) *
      (∏ q ∈ arn_terminals W, chrFactor true q) ≤
      chrL true ^ (∑ q ∈ W, branchCost q) * (arnRatio (anchorForest n S) * arnRatio W) := by
  have pos : 0 ≤ ∏ q ∈ arn_terminals W, chrFactor true q :=
    prod_nonneg fun _ h => (chr_factor_pos true (ced_spec D (C.1 (mem_filter.mp h).1)).1.one_lt).le
  have nn : 0 ≤ arnRatio (anchorForest n S) := prod_nonneg fun _ _ => by positivity
  rw [mul_left_comm (chrL true ^ _)]
  exact mul_le_mul (chr_binary D) (chr_weight true D C) pos nn

#print axioms chr_loss
#print axioms chr_lambda
#print axioms chr_seven
#print axioms chr_tail
#print axioms chr_binary
#print axioms chr_complete

end FiveSeedForest
