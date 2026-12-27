import CosmosUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S L : Finset ℕ} {a b : Bool}

theorem csm_compare (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (roots : csmRoots n S b L) :
    csmTail * cinPair b * (arnRatio (anchorForest n S) * arnRatio (csmW n S b L)) ≤ csmU a := by
  have upper := csm_upper D large cost ha
  rw [clv_split D] at upper
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (csm_tail D hb roots)
    (show 0 ≤ arnRatio (anchorForest n S) from prod_nonneg fun _ _ => by positivity)).trans upper

/-- Apply a weighted lower bound for the two disjoint forests, at any
rate at least one. Only the binary index and the two flags at 11 then remain. -/
theorem csm_complete {l z : ℚ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 9)
    (ha : a = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (roots : csmRoots n S b L) (rate : 1 ≤ l)
    (bound : z ≤ l^(∑ q ∈ csmW n S b L, branchCost q) *
      (arnRatio (anchorForest n S) * arnRatio (csmW n S b L))) :
    let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
    l^csmD b * (csmTail * cinPair b * z) ≤ l^m * csmU a := by
  intro m
  let v := ∑ q ∈ csmW n S b L, branchCost q
  let G := arnRatio (anchorForest n S) * arnRatio (csmW n S b L)
  let T := csmTail * cinPair b
  have nn : 0 ≤ l := zero_le_one.trans rate
  have step : l^(v+csmD b) ≤ l^m := pow_le_pow_right₀ rate (csm_budget D hb roots)
  have cmp : T * G ≤ csmU a := csm_compare D large cost ha hb roots
  calc
    l^csmD b * (T * z) ≤ l^csmD b * (T * (l^v * G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (csm_nonneg b)) (pow_nonneg nn _)
    _ = l^(v+csmD b) * (T * G) := by rw [pow_add]; ring
    _ ≤ l^(v+csmD b) * csmU a := mul_le_mul_of_nonneg_left cmp (pow_nonneg nn _)
    _ ≤ l^m * csmU a := mul_le_mul_of_nonneg_right step (by unfold csmU; positivity)

#print axioms csm_compare
#print axioms csm_complete

end FiveSeedForest
