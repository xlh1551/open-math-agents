import DimorphothecaCharge
import DimorphothecaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem dml_table (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let v := chvVector (sourceForest n S 2) 53
    ∃ L, cypdRoots n S b L ∧
      (v, ctoFree n S b L ∩ {7,31,127}, cypKeys n S b ∩ cytFlags b) ∈ dmlRows b := by
  intro v
  let T := sourceForest n S 2
  let E := cypKeys n S b ∩ cytFlags b
  obtain ⟨L, roots, row⟩ := dia_table D large cost hb
  refine ⟨L, roots, ?_⟩
  apply dml_filter b _ row
  change dmlFits b v E
  have shape := (cyt_cases D large cost hb).1
  have sub : E ⊆ ctoFiftyThree.toFinset := inter_subset_right.trans (dml_flags b)
  obtain ⟨fit, exact11⟩ := dml_charge D large cost hb
  constructor
  · intro s sm
    have hs : s ∈ S := shape.symm ▸ sm
    unfold v
    rw [dml_exact D shape sub hs, crw_equal (t := 53) (Or.inr rfl) T s sm]
    exact fit s hs
  · intro low
    have hs : 11 ∈ S := by rw [shape]; decide
    rw [dml_exact D shape sub hs]
    exact exact11 low

#print axioms dml_table

end FiveSeedForest
