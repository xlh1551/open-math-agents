import Spiraea53High

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

theorem sprx_range : ∀ t ∈ sprxPairs,
    58 ≤ t.2 ∧ t.2 ≤ 64 ∧ 1 ≤ t.1.2.1 ∧ t.1.2.1 ≤ 3 ∧
      ∀ q ∈ crlLabels 53, 1 ≤ fmtGet t.1 q ∧ fmtGet t.1 q ≤ 4 := by
  decide +kernel

/-- When the first charge reaches three, the index identifies the vector.
All five support labels receive a positive charge. -/
theorem sprx_three (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (three : charge (sourceForest n S 2) 11 = 3) :
    let T := sourceForest n S 2
    (chvVector T 53,kdnM n S) ∈ sprxPairs ∧ 58 ≤ kdnM n S ∧ kdnM n S ≤ 64 ∧
      1 ≤ charge T 17 ∧ charge T 17 ≤ 3 ∧
      ∀ q ∈ S, 1 ≤ charge T q ∧ charge T q ≤ 4 := by
  intro T
  have branch := (sldx_three D large cost three).1
  have ne : n.factorization 11 ≠ 2 := fun e => (by decide : ¬4 ∣ 2) (e ▸ branch)
  have pair := (sprx_high D large cost ne).2.2.1 three
  obtain ⟨lo, hi, lower, upper, all⟩ := sprx_range _ pair
  refine ⟨pair, lo, hi, lower, upper, ?_⟩
  intro q qm
  rw [(scl_equality D large cost).1] at qm
  have bounds : 1 ≤ fmtGet (chvVector T 53) q ∧ fmtGet (chvVector T 53) q ≤ 4 := all q qm
  rw [fmt_get T qm] at bounds
  exact bounds

theorem sprx_low : ∀ z ∈ sgoLowGroups,
    (fmtBits z.1 = 57 → z.1 = (1,7,3,1,1)) ∧
    (fmtBits z.1 = 73 → z.1 = (0,2,2,1,8)) := by
  decide +kernel

theorem sprx_endpoints (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    let h := chvVector (sourceForest n S 2) 53
    (kdnM n S = 57 → n.factorization 11 = 2 ∧ h = (1,7,3,1,1)) ∧
    (kdnM n S = 73 → h = if n.factorization 11 = 2 then (0,2,2,1,8) else (0,0,3,5,5)) := by
  intro h
  by_cases eq : n.factorization 11 = 2
  · obtain ⟨_, _, M, hit, _⟩ := sgo_complete D large cost eq
    have ends := sprx_low (h,M) hit
    change (fmtBits h = 57 → h = (1,7,3,1,1)) ∧ (fmtBits h = 73 → h = (0,2,2,1,8)) at ends
    have bits : fmtBits h = kdnM n S := (mlw_index D (scl_equality D large cost).1).2.1
    rw [bits] at ends
    rw [if_pos eq]
    exact ⟨fun lo => ⟨eq, ends.1 lo⟩, ends.2⟩
  obtain ⟨lo, _, _, top⟩ := sprx_high D large cost eq
  rw [if_neg eq]
  exact ⟨fun e => ((by decide : ¬58 ≤ 57) (lo.trans e.le)).elim, top⟩

theorem sprx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) :
    57 ≤ kdnM n S ∧ kdnM n S ≤ 73 := by
  by_cases eq : n.factorization 11 = 2
  · obtain ⟨lo, hi, _⟩ := sgo_complete D large cost eq
    exact ⟨lo, hi⟩
  obtain ⟨lo, hi, _⟩ := sprx_high D large cost eq
  exact ⟨(by decide : 57 ≤ 58).trans lo, hi⟩

#print axioms sprx_range
#print axioms sprx_three
#print axioms sprx_low
#print axioms sprx_endpoints
#print axioms sprx_complete

end FiveSeedForest
