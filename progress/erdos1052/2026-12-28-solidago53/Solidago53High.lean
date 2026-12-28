import Solidago53Blocks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

/-- Classification on the branch where the exponent at eleven differs from two. -/
theorem sldx_high (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    let h := chvVector (sourceForest n S 2) 53
    54 ≤ kdnM n S ∧ kdnM n S ≤ 73 ∧
    ∃ M, (h,M) ∈ sgoHighGroups ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
      Disjoint A.toFinset (kdnOutside n S false) :=
  sgo_apply (b := false) D large cost (by simp [ne]) sldxBlocks sldx_cover sldx_tests

theorem sldx_keys : ∀ z ∈ sgoHighGroups, ∀ A ∈ z.2,
    9 ≤ A.toFinset.card ∧ (7 ∈ A ∧ 31 ∈ A ∨ 31 ∈ A ∧ 127 ∈ A ∨
      7 ∈ A ∧ 127 ∈ A ∧ 3391 ∈ A) := by
  decide +kernel

/-- At least two of the three small bare keys are selected. -/
theorem sldx_anchor (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    let F := lotChosen n S
    9 ≤ F.card ∧ (7 ∈ F ∧ 31 ∈ F ∨ 31 ∈ F ∧ 127 ∈ F ∨ 7 ∈ F ∧ 127 ∈ F ∧ 3391 ∈ F) := by
  obtain ⟨_, _, M, hit, A, pick, sub, _⟩ := sldx_high D large cost ne
  obtain ⟨size, keys⟩ := sldx_keys _ hit _ pick
  have keep (q : ℕ) (m : q ∈ A) := sub (List.mem_toFinset.mpr m)
  refine ⟨size.trans (card_le_card sub), ?_⟩
  rcases keys with ⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩
  · exact Or.inl ⟨keep _ a, keep _ b⟩
  · exact Or.inr (Or.inl ⟨keep _ a, keep _ b⟩)
  exact Or.inr (Or.inr ⟨keep _ a, keep _ b, keep _ c⟩)

#print axioms sldx_high
#print axioms sldx_keys
#print axioms sldx_anchor

end FiveSeedForest
