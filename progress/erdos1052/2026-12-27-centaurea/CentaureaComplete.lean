import CentaureaOverlap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S O : Finset ℕ}

theorem ctr_complete (D : Data n S) :
    cedFloor (crdOutside n S) * (∏ s ∈ S, ctrFactor s (charge (sourceForest n S 2) s)) ≤
      arnRatio (anchorForest n S) :=
  (mul_le_mul_of_nonneg_left (ctr_paid D) (ced_floor_pos _).le).trans (ced_complete D)

-- Later finite tests need only use the omissions certified in a given case.
def ctrFloor (seven thirtyOne : Bool) : ℚ :=
  (if seven then 1 else 51/64) *
    ((if thirtyOne then 1 else 243/256) * (507/512 * (3071/3072)))

theorem ctr_floor {seven thirtyOne : Bool}
    (h7 : seven = true → 7 ∈ O) (h31 : thirtyOne = true → 31 ∈ O) :
    ctrFloor seven thirtyOne ≤ cedFloor O := by
  unfold ctrFloor cedFloor
  split_ifs <;> norm_num <;> tauto

theorem ctr_selected (D : Data n S) {seven thirtyOne : Bool}
    (h7 : seven = true → 7 ∈ crdOutside n S)
    (h31 : thirtyOne = true → 31 ∈ crdOutside n S) :
    ctrFloor seven thirtyOne * (∏ s ∈ S, ctrFactor s (charge (sourceForest n S 2) s)) ≤
      arnRatio (anchorForest n S) := by
  apply le_trans _ (ctr_complete D)
  exact mul_le_mul_of_nonneg_right (ctr_floor h7 h31)
    (prod_nonneg fun _ sm => (ctr_pos D sm _).le)

#print axioms ctr_complete
#print axioms ctr_floor
#print axioms ctr_selected

end FiveSeedForest
