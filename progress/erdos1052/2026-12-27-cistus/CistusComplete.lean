import CistusTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

def cisBound (a : Bool) : ℚ :=
  chrL true ^ cinD a * (cinTail * cinPair a * cisFloor a)

noncomputable def cisCost (n : ℕ) (S : Finset ℕ) (a : Bool) : ℚ :=
  (∏ q ∈ cedPaid n S, chrY false q) * (∏ q ∈ cisPaid n S a, cinFactor q)

theorem cis_nonneg (a : Bool) : 0 ≤ cisBound a :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (chr_rate true)) _)
    (mul_nonneg (cin_nonneg a) (cis_floor_pos a).le)

theorem cis_cost_pos (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    0 < cisCost n S a :=
  mul_pos (prod_pos fun _ qm => chr_y_pos false (cis_left D qm).1.one_lt)
    (prod_pos fun _ qm => cin_pos (cis_right D ha qm).1.one_lt)

theorem cis_split (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    cisFloor a * cisCost n S a ≤
      (∏ q ∈ arn_terminals (anchorForest n S), chrY false q) *
      (∏ q ∈ arn_terminals (cinW n S a), cinFactor q) := by
  apply le_trans (mul_le_mul_of_nonneg_right ((cis_free D ha).trans (cis_union D ha))
    (cis_cost_pos D ha).le)
  apply le_of_eq
  unfold cisCost
  rw [mul_comm _ ((∏ q ∈ cedPaid n S, chrY false q) * _), mul_mul_mul_comm]
  unfold cedPaid cedFree cisPaid cisFree
  rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not]

/-- After the free terminals have been accounted for, it remains to give
a lower bound for the two paid products in terms of the label counts. -/
theorem cis_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 5)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cisBound a * cisCost n S a ≤ chrL true ^ m * cinU a := by
  intro m
  apply le_trans _ (cin_complete D large cost ha)
  unfold cisBound
  rw [mul_assoc, mul_assoc (cinTail * cinPair a)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cis_split D ha) (cin_nonneg a))
    (pow_nonneg (zero_le_one.trans (chr_rate true)) _)

#print axioms cis_nonneg
#print axioms cis_cost_pos
#print axioms cis_split
#print axioms cis_complete

end FiveSeedForest
