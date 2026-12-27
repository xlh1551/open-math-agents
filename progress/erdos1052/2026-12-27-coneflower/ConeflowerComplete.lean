import ConeflowerTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {a : Bool}

theorem cnf_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (ha : a = true ↔ n.factorization 11 = 2) :
    cnfTail * cinPair a * (arnRatio (anchorForest n S) * arnRatio (cnfW n S a)) ≤ cinU a := by
  have upper := clv_upper D large ha
  rw [clv_split D] at upper
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (cnf_tail D cost ha)
    (show 0 ≤ arnRatio (anchorForest n S) from prod_nonneg fun _ _ => by positivity)).trans upper

/-- Apply a weighted lower bound for the two disjoint forests, at any
rate at least one. Only the binary index and the flag at 11 then remain. -/
theorem cnf_complete {l z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) ≤ 8)
    (ha : a = true ↔ n.factorization 11 = 2) (rate : 1 ≤ l)
    (bound : z ≤ l^(∑ q ∈ cnfW n S a, branchCost q) *
      (arnRatio (anchorForest n S) * arnRatio (cnfW n S a))) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    l^cnfD a * (cnfTail * cinPair a * z) ≤ l^m * cinU a := by
  intro m
  let v := ∑ q ∈ cnfW n S a, branchCost q
  let G := arnRatio (anchorForest n S) * arnRatio (cnfW n S a)
  let T := cnfTail * cinPair a
  have nn : 0 ≤ l := zero_le_one.trans rate
  have step : l^(v+cnfD a) ≤ l^m := pow_le_pow_right₀ rate (cnf_budget D large cost ha)
  have cmp : T * G ≤ cinU a := cnf_compare D large cost ha
  calc
    l^cnfD a * (T * z) ≤ l^cnfD a * (T * (l^v * G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (cnf_nonneg a)) (pow_nonneg nn _)
    _ = l^(v+cnfD a) * (T * G) := by rw [pow_add]; ring
    _ ≤ l^(v+cnfD a) * cinU a := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ l^m * cinU a := mul_le_mul_of_nonneg_right step (by unfold cinU; positivity)

#print axioms cnf_compare
#print axioms cnf_complete

end FiveSeedForest
