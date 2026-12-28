import Solidago53Exception

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

/-- The dyadic index is uniformly bounded on both classifications. -/
theorem sldx_cap (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    54 ≤ kdnM n S ∧ kdnM n S ≤ 73 := by
  by_cases eq : n.factorization 11 = 2
  · obtain ⟨lo, hi, _⟩ := sgo_complete D large cost eq
    exact ⟨(by decide : 54 ≤ 57).trans lo, hi⟩
  obtain ⟨lo, hi, _⟩ := sldx_high D large cost eq
  exact ⟨lo, hi⟩

/-- Uniform primary classification. The selected mask lies in the actual
key set and excludes its elements from the entire outside forest. -/
theorem sldx_complete {b : Bool} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    charge (sourceForest n S 2) 11 ≤ 3 ∧
    (if b then 57 else 54) ≤ kdnM n S ∧ kdnM n S ≤ 73 ∧
    ∃ M, (h,M) ∈ sgoGroups b ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
      Disjoint A.toFinset (kdnOutside n S b) := by
  refine ⟨sli_complete D large cost, ?_⟩
  cases b
  · exact sldx_high D large cost (fun eq => Bool.false_ne_true (ha.mpr eq))
  exact sgo_complete D large cost (ha.mp rfl)

#print axioms sldx_cap
#print axioms sldx_complete

end FiveSeedForest
