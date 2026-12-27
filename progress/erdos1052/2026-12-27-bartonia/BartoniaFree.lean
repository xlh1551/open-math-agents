import BartoniaRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n F k : ℕ} {S : Finset ℕ}

-- Retain the exact 4/7 left by Arnica's unpaid leaf estimate.
theorem bto_floor (D : Data n S) (no : ¬3∣F)
    (zero : ∀ s∈S,charge (forest (ordinary n S) F) s=0) :
    4/7≤arnRatio (forest (ordinary n S) F) := by
  let W := forest (ordinary n S) F
  let L := arn_terminals W
  have forms : ∀ r∈L.erase 7,∃ v : ℕ,3<v ∧ Odd v ∧ r+1=2^v := by
    intro r rm
    obtain ⟨ne,m⟩ := mem_erase.mp rm
    obtain ⟨v,big,odd,rv⟩ := arn_form D no zero m
    refine ⟨v,?_,odd,rv⟩
    by_contra! lt
    rw [show v=3 by omega] at rv
    omega
  have series := arn_odd_leaf_series (by decide : 3≤(3:ℕ)) ⟨1,rfl⟩ forms
  norm_num1 at series
  have loss : (∑ r∈L,arn_weight r)≤(∑ r∈L.erase 7,arn_weight r)+1/6 := by
    by_cases m : 7∈L
    · have exactSum := sum_erase_add _ arn_weight m
      rw [show arn_weight 7=1/6 by norm_num [arn_weight]] at exactSum
      exact exactSum.ge
    rw [erase_eq_of_notMem m]
    linarith
  have upper : 1-arnRatio W≤2*∑ r∈L,arn_weight r := arn_deficit_bound D (filter_subset _ _)
  change 4/7≤arnRatio W
  linarith

theorem bto_paid (D : Data n S) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n) (no : ¬3∣F)
    (low : 2^k<F) (high : 8*F≤9*2^k) :
    0<oddCost S (forest (ordinary n S) F) := by
  let T := forest (ordinary n S) F
  by_contra! unpaid
  have zero : ∀ s∈S,charge T s=0 := by
    intro s m
    have le : charge T s≤oddCost S T :=
      single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) m
    exact Nat.eq_zero_of_le_zero (le.trans unpaid)
  have ratio : arnRatio T=(F:ℚ)/2^(charge T 2) := arn_ratio D (by omega) clean cap zero
  have lower : 4/7≤arnRatio T := bto_floor D no zero
  have upper := arn_upper T
  rw [ratio] at lower upper
  have left : 4*(2:ℕ)^(charge T 2)≤7*F := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at lower
    rw [mul_comm (F:ℚ)] at lower
    exact_mod_cast lower
  have right : F≤2^(charge T 2) := by exact_mod_cast (div_le_one (by positivity)).mp upper
  have jump := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (low.trans_le right)
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤charge T 2 by omega)
  rw [pow_succ] at bound
  omega

#print axioms bto_floor
#print axioms bto_paid

end FiveSeedForest
