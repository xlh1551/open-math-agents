import Senna53Tail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

def snnFive : ChvVector := (5,3,2,0,3)

def snnVectors : List ChvVector :=
  [(4,2,2,2,3), (4,4,3,1,1), (4,5,1,1,2), snnFive]

def snnKeys : Finset ℕ :=
  {7,31,37,43,67,127,151,157,271,631,967,1087,8191,10111}

theorem snn_low : ∀ z ∈ sgoLowGroups, z.1.1 ≤ 2 := by
  decide +kernel

theorem snn_high : ∀ z ∈ sgoHighGroups, 4 ≤ z.1.1 →
    z.1 ∈ snnVectors ∧ z.1.1 ≤ 5 ∧
      (z.1.1 = 5 → z.1 = snnFive ∧ ∀ A ∈ z.2, A.toFinset = snnKeys) := by
  decide +kernel

variable {n : ℕ} {S : Finset ℕ}

/-- The low case cannot reach four. Only the upper part of the high
classification is needed for the charge bound and the equality case. -/
theorem snn_tail (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (four : 4 ≤ charge (sourceForest n S 2) 11) :
    let h := chvVector (sourceForest n S 2) 53
    n.factorization 11 ≠ 2 ∧ h ∈ snnVectors ∧ h.1 ≤ 5 ∧
      (h.1 = 5 → h = snnFive ∧ snnKeys ⊆ lotChosen n S) := by
  intro h
  have ne : n.factorization 11 ≠ 2 := by
    intro eq
    obtain ⟨_, _, M, hit, _⟩ := sgo_complete D large cost eq
    have small : charge (sourceForest n S 2) 11 ≤ 2 := snn_low _ hit
    omega
  have cap : charge (sourceForest n S 2) 11 ≤ 13 := by
    have total := fmt_count (sourceForest n S 2)
    rw [←(scl_equality D large cost).1, cost] at total
    simp only [fmtTotal, chvVector] at total
    omega
  obtain ⟨M, hit, A, pick, sub, _⟩ := snn_band D large cost ne snn_cover snn_tests four cap
  obtain ⟨listed, limit, sharp⟩ := snn_high _ hit four
  refine ⟨ne, listed, limit, ?_⟩
  intro five
  obtain ⟨vector, keys⟩ := sharp five
  exact ⟨vector, (keys A pick) ▸ sub⟩

theorem snn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    charge (sourceForest n S 2) 11 ≤ 5 := by
  by_cases four : 4 ≤ charge (sourceForest n S 2) 11
  · exact (snn_tail D large cost four).2.2.1
  omega

#print axioms snn_low
#print axioms snn_high
#print axioms snn_tail
#print axioms snn_complete

end FiveSeedForest
