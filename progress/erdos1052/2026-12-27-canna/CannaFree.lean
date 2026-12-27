import CandytuftComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n b E d i F j k t : ℕ} {S : Finset ℕ}

theorem cnn_index (low : 1/2 < (F:ℚ)/2^j) (high : (F:ℚ)/2^k ≤ 1) :
    j ≤ k := by
  have lower : F ≤ 2^k := by exact_mod_cast (div_le_one (by positivity)).mp high
  have upper : 2^j < 2*F := by
    have h := (lt_div_iff₀ (by positivity)).mp low
    exact_mod_cast (show (2:ℚ)^j < 2*(F:ℚ) by linarith)
  by_contra! lt
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ j by omega)
  rw [pow_succ] at bound
  omega

theorem cnn_high {T : Finset ℕ} {r : ℕ} (low : 1-1/(2:ℚ)^t < arnRatio T)
    (m : r ∈ T) : 2^t < r+1 := by
  have gap := low.trans_le (arn_single m)
  field_simp at gap
  exact_mod_cast (show (2:ℚ)^t < (r:ℚ)+1 by linarith only [gap])

-- A deficit below 1/2^t excludes every terminal of exponent at most t.
-- The next possible exponents are t+2, t+4, ... .
theorem cnn_free (D : Data n S) (pos : 0 < F) (clean : ∀ s ∈ insert 2 S, ¬s ∣ F)
    (cap : F*shiftProduct (forest (ordinary n S) F) ∣ 2*n) (no : ¬3 ∣ F)
    (base : 3 ≤ t) (odd : Odd t)
    (low : 1-1/(2:ℚ)^t < (F:ℚ)/2^k)
    (high : (F:ℚ)/2^k < 1-16/(21*(2:ℚ)^t)) :
    0 < oddCost S (forest (ordinary n S) F) := by
  let T := forest (ordinary n S) F
  by_contra! unpaid
  have zero : ∀ s ∈ S, charge T s = 0 := by
    intro s m
    have le : charge T s ≤ oddCost S T :=
      single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) m
    exact Nat.eq_zero_of_le_zero (le.trans unpaid)
  have ratio : arnRatio T = (F:ℚ)/2^(charge T 2) := arn_ratio D pos clean cap zero
  have lower : 1/2 < arnRatio T := arn_half D no zero
  have upper := arn_upper T
  rw [ratio] at lower upper
  have big : (8:ℚ) ≤ 2^t := by
    exact_mod_cast (show 8 ≤ (2:ℕ)^t from Nat.pow_le_pow_right (by decide : 0<2) base)
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 1)
    (by norm_num : (0:ℚ) < 8) big
  have same : charge T 2 = k := le_antisymm
    (cnn_index lower (high.le.trans (sub_le_self _ (by positivity))))
    (cnn_index (by linarith only [low, small]) upper)
  rw [same] at ratio
  rw [←ratio] at low high
  have forms : ∀ r ∈ arn_terminals T, ∃ v : ℕ, t < v ∧ Odd v ∧ r+1 = 2^v := by
    intro r m
    obtain ⟨v, _, ov, rv⟩ := arn_form D no zero m
    have gt := cnn_high low (mem_filter.mp m).1
    exact ⟨v, (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega), ov, rv⟩
  have series := arn_odd_leaf_series base odd forms
  have estimate : 1-arnRatio T ≤ 2*∑ r ∈ arn_terminals T, arn_weight r :=
    arn_deficit_bound D (filter_subset _ _)
  have scaled := mul_le_mul_of_nonneg_left estimate (show 0 ≤ 21*(2:ℚ)^t by positivity)
  have cut := (div_lt_iff₀ (by positivity : 0 < 21*(2:ℚ)^t)).mp
    (show 16/(21*(2:ℚ)^t) < 1-arnRatio T by linarith only [high])
  linarith only [series, scaled, cut]

#print axioms cnn_index
#print axioms cnn_high
#print axioms cnn_free

end FiveSeedForest
