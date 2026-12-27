import CotinusWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S W : Finset ℕ}

theorem cti_loss (b : Bool) (q : ℕ) : 1-2*((1:ℚ)/(q+1)) ≤ ctiY b q := by
  have eq : 1-2*((1:ℚ)/(q+1)) = ((q:ℚ)-1)/(q+1) := by field_simp; ring
  rw [eq, ctiY]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (cti_unit b q).2 _) (by positivity)

theorem cti_lambda : ctiL true = 13000/12999 := by norm_num [ctiL, ctiNum]

theorem cti_values :
    ctiY false 7 = 6429641/8000000 ∧
    ctiY false 31 = 7608879/8000000 ∧
    ctiY false 127 = 126995749/128000000 ∧
    ctiY false 8191 = 2047618421/2048000000 := by
  norm_num [ctiY, ctiC, show ctiScale false 7 = 570359 by decide +kernel,
    show ctiScale false 31 = 564484 by decide +kernel,
    show ctiScale false 127 = 4251 by decide +kernel,
    show ctiScale false 8191 = 526316 by decide +kernel]

theorem cti_free (h : q ∈ ([7,31,127,8191] : List ℕ)) :
    ctiY false q ≤ ctiFactor true q := by
  have spec : ∀ p ∈ ([7,31,127,8191] : List ℕ), 1 < p ∧ ctiScale true p ≤ ctiScale false p :=
    by decide +kernel
  obtain ⟨lo, le⟩ := spec q h
  have c : ctiC true q ≤ ctiC false q :=
    div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  have step : ctiY false q ≤ ctiY true q :=
    div_le_div_of_nonneg_right (sub_le_sub_left c _) (by positivity)
  exact step.trans (le_mul_of_one_le_left (cti_y_pos true lo).le (one_le_pow₀ (cti_rate true)))

theorem cti_order {j : ℕ} (hit : 2^j ∣ q+1) (miss : ¬2^(j+1) ∣ q+1) :
    branchCost q = j := by
  unfold branchCost
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge
    (fun h => miss ((padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mpr h))))
    ((padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp hit)

theorem cti_gain (h : q ∈ ([7,31,127] : List ℕ)) :
    (2001/2000 : ℚ) * ctiY false q ≤ ctiFactor true q := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl
  · have val : branchCost 7 = 3 := cti_order (by decide) (by decide)
    norm_num [ctiFactor, cti_lambda, val, ctiY, ctiC,
      show ctiScale true 7 = 566850 by decide +kernel,
      show ctiScale false 7 = 570359 by decide +kernel]
  · have val : branchCost 31 = 5 := cti_order (by decide) (by decide)
    norm_num [ctiFactor, cti_lambda, val, ctiY, ctiC,
      show ctiScale true 31 = 553133 by decide +kernel,
      show ctiScale false 31 = 564484 by decide +kernel]
  · have val : branchCost 127 = 7 := cti_order (by decide) (by decide)
    norm_num [ctiFactor, cti_lambda, val, ctiY, ctiC,
      show ctiScale true 127 = 0 by decide +kernel,
      show ctiScale false 127 = 4251 by decide +kernel]

theorem cti_last : (1:ℚ) ≤ ctiFactor true 8191 := by
  have val : branchCost 8191 = 13 := cti_order (by decide) (by decide)
  norm_num [ctiFactor, cti_lambda, val, ctiY, ctiC,
    show ctiScale true 8191 = 0 by decide +kernel]

/-- At the outside rate the coefficient vanishes above 12999. A single
dyadic occurrence then pays for the entire terminal loss. -/
theorem cti_tail (res : q%6 = 1) (big : 13000 < q+1) :
    (1:ℚ) ≤ ctiFactor true q := by
  have hv : 1 ≤ branchCost q := by
    unfold branchCost
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) (by omega)
  have rate : ctiL true ≤ ctiL true ^ branchCost q := by
    simpa only [pow_one] using pow_le_pow_right₀ (cti_rate true) hv
  have hq : 13000 ≤ q := by omega
  have low : (13000:ℚ) ≤ q := by exact_mod_cast hq
  apply le_trans _ (mul_le_mul_of_nonneg_right rate (cti_y_pos true (show 1 < q by omega)).le)
  rw [cti_lambda, ctiY, ctiC, cti_zero hq, ←mul_div_assoc,
    one_le_div (by positivity : (0:ℚ) < q+1)]
  norm_num
  linarith only [low]

theorem cti_binary (D : Data n S) :
    (∏ q ∈ arn_terminals (anchorForest n S), ctiY false q) ≤ arnRatio (anchorForest n S) := by
  have one : ctiL false = 1 := by norm_num [ctiL, ctiNum]
  simpa only [ctiFactor, one, one_pow, one_mul] using cti_weight false D (chr_anchor n S)

theorem cti_complete (D : Data n S) (C : chrClosed n S W) :
    (∏ q ∈ arn_terminals (anchorForest n S), ctiY false q) *
      (∏ q ∈ arn_terminals W, ctiFactor true q) ≤
      ctiL true ^ (∑ q ∈ W, branchCost q) * (arnRatio (anchorForest n S) * arnRatio W) := by
  have pos : 0 ≤ ∏ q ∈ arn_terminals W, ctiFactor true q :=
    prod_nonneg fun _ h => (cti_factor_pos true (ced_spec D (C.1 (mem_filter.mp h).1)).1.one_lt).le
  have nn : 0 ≤ arnRatio (anchorForest n S) := prod_nonneg fun _ _ => by positivity
  rw [mul_left_comm (ctiL true ^ _)]
  exact mul_le_mul (cti_binary D) (cti_weight true D C) pos nn

/-- The necessary terminal comparison at cost nine, for any admissible
choice of the four or five large roots. -/
theorem cti_compare {a b : Bool} {L : Finset ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11)
    (roots : csmRoots n S b L) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    let X := ∏ q ∈ arn_terminals (anchorForest n S), ctiY false q
    let Y := ∏ q ∈ arn_terminals (csmW n S b L), ctiFactor true q
    ctiL true ^ csmD b * (csmTail * cinPair b * (X * Y)) ≤ ctiL true ^ m * csmU a :=
  csm_complete D large cost ha hb roots (cti_rate true) (cti_complete D (csm_closed D hb roots))

#print axioms cti_loss
#print axioms cti_lambda
#print axioms cti_values
#print axioms cti_free
#print axioms cti_order
#print axioms cti_gain
#print axioms cti_last
#print axioms cti_tail
#print axioms cti_binary
#print axioms cti_complete
#print axioms cti_compare

end FiveSeedForest
