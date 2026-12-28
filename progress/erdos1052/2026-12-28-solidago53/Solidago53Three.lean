import Solidago53High

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 4096

variable {n : ℕ} {S : Finset ℕ}

def sldxExcept : ChvVector := (3,2,3,2,3)

def sldxKeys : Finset ℕ := {31,37,43,67,127,151,157,211,271,607,631,967,3391}

def sldxLimit : Finset ℕ := insert 8191 (insert 10111 sldxKeys)

theorem sldx_rows3 : ∀ z ∈ sgoHighGroups, z.1.1 = 3 →
    fmtBits z.1 ≤ 66 ∧ ∀ A ∈ z.2, 31 ∈ A ∧ 12 ≤ A.toFinset.card ∧
      (z.1 ≠ sldxExcept → 7 ∈ A) ∧
      (z.1 = sldxExcept → sldxKeys ⊆ A.toFinset ∧ (8191 ∈ A ∨ 10111 ∈ A)) := by
  decide +kernel

/-- Charge three selects 31 and usually 7. The exceptional vector
requires thirteen specific keys and at least one of two additional keys. -/
theorem sldx_three (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (three : charge (sourceForest n S 2) 11 = 3) :
    let h := chvVector (sourceForest n S 2) 53
    let F := lotChosen n S
    4 ∣ n.factorization 11 ∧ kdnM n S ≤ 66 ∧ 31 ∈ F ∧ 12 ≤ F.card ∧
      (h ≠ sldxExcept → 7 ∈ F) ∧
      (h = sldxExcept → sldxKeys ⊆ F ∧ (8191 ∈ F ∨ 10111 ∈ F)) := by
  intro h F
  have ne : n.factorization 11 ≠ 2 := by
    intro eq
    obtain ⟨_, _, M, hit, _⟩ := sgo_complete D large cost eq
    have two : charge (sourceForest n S 2) 11 ≤ 2 := snn_low _ hit
    omega
  obtain ⟨shape, branch⟩ := scl_equality D large cost
  obtain ⟨_, _, M, hit, A, pick, sub, _⟩ := sldx_high D large cost ne
  obtain ⟨cap, all⟩ := sldx_rows3 _ hit three
  obtain ⟨key, size, usual, rare⟩ := all A pick
  have keep (q : ℕ) (m : q ∈ A) := sub (List.mem_toFinset.mpr m)
  have limit : kdnM n S ≤ 66 := by
    rw [←(mlw_index D shape).2.1]
    exact cap
  refine ⟨branch.resolve_left ne, limit, keep _ key, size.trans (card_le_card sub),
    fun miss => keep _ (usual miss), ?_⟩
  intro vector
  obtain ⟨base, extra⟩ := rare vector
  exact ⟨base.trans sub, extra.imp (keep 8191) (keep 10111)⟩

#print axioms sldx_rows3
#print axioms sldx_three

end FiveSeedForest
