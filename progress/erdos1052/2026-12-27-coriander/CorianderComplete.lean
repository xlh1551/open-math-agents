import CorianderWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S W : Finset ℕ}

theorem cdr_loss (b : Bool) (q : ℕ) : 1-2*((1:ℚ)/(q+1)) ≤ cdrY b q := by
  have eq : 1-2*((1:ℚ)/(q+1)) = ((q:ℚ)-1)/(q+1) := by field_simp; ring
  rw [eq, cdrY]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (cdr_unit b q).2 _) (by positivity)

theorem cdr_lambda : cdrL true = 8192/8191 := by norm_num [cdrL, cdrNum]

theorem cdr_values :
    cdrY false 7 = 321479/400000 ∧ cdrY false 31 = 30435477/32000000 ∧
    cdrY false 127 = 3174771/3200000 ∧ cdrY false 8191 = 2047618421/2048000000 := by
  norm_num [cdrY, cdrC, show cdrScale false 7 = 570420 by decide,
    show cdrScale false 31 = 564523 by decide, show cdrScale false 127 = 9160 by decide,
    show cdrScale false 8191 = 526316 by decide]

theorem cdr_free (h : q ∈ ([7,31,127,8191] : List ℕ)) :
    cdrY false q ≤ cdrFactor true q := by
  have spec : ∀ p ∈ ([7,31,127,8191] : List ℕ), 1 < p ∧ cdrScale true p ≤ cdrScale false p :=
    by decide +kernel
  obtain ⟨lo, le⟩ := spec q h
  have c : cdrC true q ≤ cdrC false q :=
    div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  have step : cdrY false q ≤ cdrY true q :=
    div_le_div_of_nonneg_right (sub_le_sub_left c _) (by positivity)
  exact step.trans (le_mul_of_one_le_left (cdr_y_pos true lo).le (one_le_pow₀ (cdr_rate true)))

/-- At the outside rate the coefficient vanishes above 8191. A single
dyadic occurrence then pays for the entire terminal loss. -/
theorem cdr_tail (res : q%6 = 1) (big : 8192 < q+1) :
    (1:ℚ) ≤ cdrFactor true q := by
  have hv : 1 ≤ branchCost q := by
    unfold branchCost
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)
  have rate : cdrL true ≤ cdrL true ^ branchCost q := by
    simpa only [pow_one] using pow_le_pow_right₀ (cdr_rate true) hv
  have hq : 8192 ≤ q := by omega
  have low : (8192:ℚ) ≤ q := by exact_mod_cast hq
  apply le_trans _ (mul_le_mul_of_nonneg_right rate (cdr_y_pos true (show 1 < q by omega)).le)
  rw [cdr_lambda, cdrY, cdrC, cdr_zero hq, ←mul_div_assoc,
    one_le_div (by positivity : (0:ℚ) < q+1)]
  norm_num
  linarith only [low]

theorem cdr_binary (D : Data n S) :
    (∏ q ∈ arn_terminals (anchorForest n S), cdrY false q) ≤ arnRatio (anchorForest n S) := by
  have one : cdrL false = 1 := by norm_num [cdrL, cdrNum]
  simpa only [cdrFactor, one, one_pow, one_mul] using cdr_weight false D (chr_anchor n S)

theorem cdr_complete (D : Data n S) (C : chrClosed n S W) :
    (∏ q ∈ arn_terminals (anchorForest n S), cdrY false q) *
      (∏ q ∈ arn_terminals W, cdrFactor true q) ≤
      cdrL true ^ (∑ q ∈ W, branchCost q) * (arnRatio (anchorForest n S) * arnRatio W) := by
  have pos : 0 ≤ ∏ q ∈ arn_terminals W, cdrFactor true q :=
    prod_nonneg fun _ h => (cdr_factor_pos true (ced_spec D (C.1 (mem_filter.mp h).1)).1.one_lt).le
  have nn : 0 ≤ arnRatio (anchorForest n S) := prod_nonneg fun _ _ => by positivity
  rw [mul_left_comm (cdrL true ^ _)]
  exact mul_le_mul (cdr_binary D) (cdr_weight true D C) pos nn

/-- The comparison through cost eight, before collecting the free
and paid factors or enumerating the binary charge vectors. -/
theorem cdr_compare {a : Bool} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (ha : a = true ↔ n.factorization 11 = 2) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    let X := ∏ q ∈ arn_terminals (anchorForest n S), cdrY false q
    let Y := ∏ q ∈ arn_terminals (cnfW n S a), cdrFactor true q
    cdrL true ^ cnfD a * (cnfTail * cinPair a * (X * Y)) ≤ cdrL true ^ m * cinU a :=
  cnf_complete D large cost ha (cdr_rate true) (cdr_complete D (cnf_closed D ha))

#print axioms cdr_loss
#print axioms cdr_lambda
#print axioms cdr_values
#print axioms cdr_free
#print axioms cdr_tail
#print axioms cdr_binary
#print axioms cdr_complete
#print axioms cdr_compare

end FiveSeedForest
