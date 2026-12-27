import CornflowerTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

def cflBound (a : Bool) : ℚ :=
  cdrL true ^ cnfD a * (cnfTail * cinPair a * cflFloor a)

noncomputable def cflCost (n : ℕ) (S : Finset ℕ) (a : Bool) : ℚ :=
  (∏ q ∈ cedPaid n S, cdrY false q) * (∏ q ∈ cflPaid n S a, cdrFactor true q)

theorem cfl_nonneg (a : Bool) : 0 ≤ cflBound a :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (cdr_rate true)) _)
    (mul_nonneg (cnf_nonneg a) (cfl_floor_pos a).le)

theorem cfl_cost_pos (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    0 < cflCost n S a :=
  mul_pos (prod_pos fun _ qm => cdr_y_pos false (cis_left D qm).1.one_lt)
    (prod_pos fun _ qm => cdr_factor_pos true (cfl_right D ha qm).1.one_lt)

theorem cfl_split (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2) :
    cflFloor a * cflCost n S a ≤
      (∏ q ∈ arn_terminals (anchorForest n S), cdrY false q) *
      (∏ q ∈ arn_terminals (cnfW n S a), cdrFactor true q) := by
  apply le_trans (mul_le_mul_of_nonneg_right ((cfl_free D ha).trans (cfl_union D ha))
    (cfl_cost_pos D ha).le)
  apply le_of_eq
  unfold cflCost
  rw [mul_comm _ ((∏ q ∈ cedPaid n S, cdrY false q) * _), mul_mul_mul_comm]
  unfold cedPaid cedFree cflPaid cflFree
  rw [prod_filter_mul_prod_filter_not, prod_filter_mul_prod_filter_not]

/-- After the free terminals have been accounted for, it remains to give
a lower bound for the two paid products in terms of the label counts. -/
theorem cfl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (ha : a = true ↔ n.factorization 11 = 2) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    cflBound a * cflCost n S a ≤ cdrL true ^ m * cinU a := by
  intro m
  apply le_trans _ (cdr_compare D large cost ha)
  unfold cflBound
  rw [mul_assoc, mul_assoc (cnfTail * cinPair a)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cfl_split D ha) (cnf_nonneg a))
    (pow_nonneg (zero_le_one.trans (cdr_rate true)) _)

#print axioms cfl_nonneg
#print axioms cfl_cost_pos
#print axioms cfl_split
#print axioms cfl_complete

end FiveSeedForest
