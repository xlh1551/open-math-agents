import Selago53G

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

def sgoBlocks : List (ℕ × ℕ) := [
  (0,17), (18,29), (30,44), (45,45), (46,46), (47,57),
  (58,83), (84,87), (88,98), (99,215), (216,225), (226,227),
  (228,239), (240,253), (254,254), (255,255), (256,256), (257,268),
  (269,296), (297,413), (414,433), (434,447), (448,464), (465,590),
  (591,631), (632,646), (647,803), (804,855), (856,1064), (1065,1364),
  (1365,1700), (1701,2100), (2101,2548)]

theorem sgo_cover : sdqCover sgoBlocks := by
  decide +kernel

theorem sgo_tests : ∀ z ∈ sgoBlocks, sdqBatch true (sgoRows true) z.1 z.2 = true := by
  simp only [sgoBlocks, List.forall_mem_cons]
  exact ⟨sgo_00, sgo_01, sgo_02, sgo_03, sgo_04, sgo_05, sgo_06, sgo_07,
  sgo_08, sgo_09, sgo_10, sgo_11, sgo_12, sgo_13, sgo_14, sgo_15,
  sgo_16, sgo_17, sgo_18, sgo_19, sgo_20, sgo_21, sgo_22, sgo_23,
  sgo_24, sgo_25, sgo_26, sgo_27, sgo_28, sgo_29, sgo_30, sgo_31,
  sgo_32, by simp⟩

variable {n : ℕ} {S : Finset ℕ}

/-- At binary cost thirteen and exponent two at eleven, the actual
vector is one of the 53 recorded groups with a compatible exclusion. -/
theorem sgo_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (eq : n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    57 ≤ kdnM n S ∧ kdnM n S ≤ 73 ∧
    ∃ M, (h,M) ∈ sgoLowGroups ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
      Disjoint A.toFinset (kdnOutside n S true) :=
  sgo_apply (b := true) D large cost ⟨fun _ => eq, fun _ => rfl⟩ sgoBlocks sgo_cover sgo_tests

theorem sgo_anchor (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (eq : n.factorization 11 = 2) :
    8 ≤ (lotChosen n S).card ∧
      (7 ∈ lotChosen n S ∨ 67 ∈ lotChosen n S ∧ 157 ∈ lotChosen n S) := by
  obtain ⟨_, _, M, hit, A, pick, sub, _⟩ := sgo_complete D large cost eq
  obtain ⟨size, keys⟩ := sgo_low_keys _ hit _ pick
  refine ⟨size.trans (card_le_card sub), ?_⟩
  rcases keys with first|⟨a,b⟩
  · exact Or.inl (sub (List.mem_toFinset.mpr first))
  exact Or.inr ⟨sub (List.mem_toFinset.mpr a), sub (List.mem_toFinset.mpr b)⟩

#print axioms sgo_cover
#print axioms sgo_tests
#print axioms sgo_complete
#print axioms sgo_anchor

end FiveSeedForest
