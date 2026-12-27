import ComfreyTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

def cmfBound (a : Bool) : ℚ :=
  cmbL true ^ colD a * (colTail * cinPair a * cmfFloor a)

noncomputable def cmfCost (n : ℕ) (S : Finset ℕ) (a : Bool) : ℚ :=
  (∏ q ∈ cedPaid n S, cmbY false q) * (∏ q ∈ cmfPaid n S a, cmbFactor true q)

theorem cmf_nonneg (a : Bool) : 0 ≤ cmfBound a :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (cmb_rate true)) _)
    (mul_nonneg (col_nonneg a) (cmf_floor_pos a).le)

theorem cmf_cost_pos (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    0 < cmfCost n S a :=
  mul_pos (prod_pos fun _ qm => cmb_y_pos false (cis_left D qm).1.one_lt)
    (prod_pos fun _ qm => cmb_factor_pos true (cmf_right D ha qm).1.one_lt)

theorem cmf_split (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    cmfFloor a * cmfCost n S a ≤
      (∏ q ∈ arn_terminals (anchorForest n S), cmbY false q) *
      (∏ q ∈ arn_terminals (colW n S a), cmbFactor true q) := by
  apply le_trans (mul_le_mul_of_nonneg_right ((cmf_free D ha).trans (cmf_union D ha))
    (cmf_cost_pos D ha).le)
  apply le_of_eq
  unfold cmfCost
  rw [mul_comm _ ((∏ q ∈ cedPaid n S, cmbY false q) * _), mul_mul_mul_comm]
  unfold cedPaid cedFree cmfPaid cmfFree
  rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not]

/-- After the free terminals have been accounted for, it remains to give
a lower bound for the two paid products in terms of the label counts. -/
theorem cmf_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 7)
    (ha : a = true ↔ n.factorization 11 = 2) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cmfBound a * cmfCost n S a ≤ cmbL true ^ m * cinU a := by
  intro m
  apply le_trans _ (cmb_compare D large cost ha)
  unfold cmfBound
  rw [mul_assoc, mul_assoc (colTail * cinPair a)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cmf_split D ha) (col_nonneg a))
    (pow_nonneg (zero_le_one.trans (cmb_rate true)) _)

#print axioms cmf_nonneg
#print axioms cmf_cost_pos
#print axioms cmf_split
#print axioms cmf_complete

end FiveSeedForest
