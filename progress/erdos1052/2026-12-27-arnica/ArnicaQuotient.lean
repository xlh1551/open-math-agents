import ArnicaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n F b k : ℕ} {S : Finset ℕ}

-- Extend the nested-quotient argument to a shifted branch. The only
-- divisibility required here counts F and all its successors together.
theorem arn_quotient (D : Data n S) (pos : 0<F) (clean : ∀ s∈insert 2 S,¬s∣F)
    (cap : F*shiftProduct (forest (ordinary n S) F)∣2*n) (no : ¬3∣F)
    (src : (2^b+1)*F=2^b*2^k+1) (base : 3≤b) (odd : Odd b) (large : 3≤k) :
    0<oddCost S (forest (ordinary n S) F) := by
  let T := forest (ordinary n S) F
  by_contra! unpaid
  have zero : ∀ s∈S,charge T s=0 := by
    intro s m
    have le : charge T s≤oddCost S T :=
      single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) m
    exact Nat.eq_zero_of_le_zero (le.trans unpaid)
  have ratio : arnRatio T=(F:ℚ)/2^(charge T 2) := arn_ratio D pos clean cap zero
  have lower : 1/2<arnRatio T := arn_half D no zero
  have upper := arn_upper T
  rw [ratio] at lower upper
  have big : 8≤(2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<2) base
  have same := arn_dyadic pos src (by omega) (by omega) lower upper
  rw [same] at ratio
  have floor := arn_floor src ratio
  have forms : ∀ r∈arn_terminals T,∃ v : ℕ,b<v ∧ Odd v ∧ r+1=2^v := by
    intro r m
    obtain ⟨v,_,ov,rv⟩ := arn_form D no zero m
    have gt := floor r (mem_filter.mp m).1
    exact ⟨v,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega),ov,rv⟩
  have series := arn_odd_leaf_series base odd forms
  have estimate : 1-arnRatio T≤2*∑r∈arn_terminals T,arn_weight r := arn_deficit_bound D (filter_subset _ _)
  rw [ratio] at estimate
  have scaled := mul_le_mul_of_nonneg_left estimate (show 0≤21*(2:ℚ)^b by positivity)
  have left : (8:ℚ)≤2^b := by exact_mod_cast big
  have right : (8:ℚ)≤2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) large
  apply arn_impossible (H:=(F:ℚ)) left right (by exact_mod_cast src)
  linarith

#print axioms arn_quotient

end FiveSeedForest
