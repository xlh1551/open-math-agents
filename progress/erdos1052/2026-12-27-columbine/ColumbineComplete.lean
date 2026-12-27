import ColumbineWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S W : Finset ℕ}

theorem cmb_loss (b : Bool) (q : ℕ) : 1-2*((1:ℚ)/(q+1)) ≤ cmbY b q := by
  have eq : 1-2*((1:ℚ)/(q+1)) = ((q:ℚ)-1)/(q+1) := by field_simp; ring
  rw [eq, cmbY]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (cmb_unit b q).2 _) (by positivity)

theorem cmb_lambda : cmbL true = 6000/5999 := by norm_num [cmbL, cmbNum]

theorem cmb_values :
    cmbY false 7 = 6429537/8000000 ∧ cmbY false 31 = 30435477/32000000 ∧
    cmbY false 127 = 3174451/3200000 ∧ cmbY false 8191 = 2047618421/2048000000 := by
  norm_num [cmbY, cmbC, show cmbScale false 7 = 570463 by decide,
    show cmbScale false 31 = 564523 by decide, show cmbScale false 127 = 21960 by decide,
    show cmbScale false 8191 = 526316 by decide]

theorem cmb_free (h : q ∈ ([7,31,127,8191] : List ℕ)) :
    cmbY false q ≤ cmbFactor true q := by
  have spec : ∀ p ∈ ([7,31,127,8191] : List ℕ), 1 < p ∧ cmbScale true p ≤ cmbScale false p :=
    by decide +kernel
  obtain ⟨lo, le⟩ := spec q h
  have c : cmbC true q ≤ cmbC false q :=
    div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  have step : cmbY false q ≤ cmbY true q :=
    div_le_div_of_nonneg_right (sub_le_sub_left c _) (by positivity)
  exact step.trans (le_mul_of_one_le_left (cmb_y_pos true lo).le (one_le_pow₀ (cmb_rate true)))

/-- At the outside rate the coefficient vanishes above 5999. A single
dyadic occurrence then pays for the entire terminal loss. -/
theorem cmb_tail (res : q%6 = 1) (big : 8192 ≤ q+1) :
    (1:ℚ) ≤ cmbFactor true q := by
  have hv : 1 ≤ branchCost q := by
    unfold branchCost
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)
  have rate : cmbL true ≤ cmbL true ^ branchCost q := by
    simpa only [pow_one] using pow_le_pow_right₀ (cmb_rate true) hv
  have hq : 6000 ≤ q := by omega
  have low : (6000:ℚ) ≤ q := by exact_mod_cast hq
  apply le_trans _ (mul_le_mul_of_nonneg_right rate (cmb_y_pos true (show 1 < q by omega)).le)
  rw [cmb_lambda, cmbY, cmbC, cmb_zero hq, ←mul_div_assoc,
    one_le_div (by positivity : (0:ℚ) < q+1)]
  norm_num
  linarith only [low]

theorem cmb_binary (D : Data n S) :
    (∏ q ∈ arn_terminals (anchorForest n S), cmbY false q) ≤ arnRatio (anchorForest n S) := by
  have one : cmbL false = 1 := by norm_num [cmbL, cmbNum]
  simpa only [cmbFactor, one, one_pow, one_mul] using cmb_weight false D (chr_anchor n S)

theorem cmb_complete (D : Data n S) (C : chrClosed n S W) :
    (∏ q ∈ arn_terminals (anchorForest n S), cmbY false q) *
      (∏ q ∈ arn_terminals W, cmbFactor true q) ≤
      cmbL true ^ (∑ q ∈ W, branchCost q) * (arnRatio (anchorForest n S) * arnRatio W) := by
  have pos : 0 ≤ ∏ q ∈ arn_terminals W, cmbFactor true q :=
    prod_nonneg fun _ h => (cmb_factor_pos true (ced_spec D (C.1 (mem_filter.mp h).1)).1.one_lt).le
  have nn : 0 ≤ arnRatio (anchorForest n S) := prod_nonneg fun _ _ => by positivity
  rw [mul_left_comm (cmbL true ^ _)]
  exact mul_le_mul (cmb_binary D) (cmb_weight true D C) pos nn

/-- The cost-six and cost-seven comparison, before collecting the free
and paid factors or enumerating the binary charge vectors. -/
theorem cmb_compare {a : Bool} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 7)
    (ha : a = true ↔ n.factorization 11 = 2) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    let X := ∏ q ∈ arn_terminals (anchorForest n S), cmbY false q
    let Y := ∏ q ∈ arn_terminals (colW n S a), cmbFactor true q
    cmbL true ^ colD a * (colTail * cinPair a * (X * Y)) ≤ cmbL true ^ m * cinU a :=
  col_complete D large cost ha (cmb_rate true) (cmb_complete D (col_closed D ha))

#print axioms cmb_loss
#print axioms cmb_lambda
#print axioms cmb_values
#print axioms cmb_free
#print axioms cmb_tail
#print axioms cmb_binary
#print axioms cmb_complete
#print axioms cmb_compare

end FiveSeedForest
