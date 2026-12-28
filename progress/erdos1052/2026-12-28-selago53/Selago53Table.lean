import Selago53High

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

def sgoGroups (b : Bool) := if b then sgoLowGroups else sgoHighGroups

def sgoRows (b : Bool) (h : ChvVector) : List (List ℕ) :=
  (sgoGroups b).flatMap (fun z => if z.1 = h then z.2 else [])

theorem sgo_group {b : Bool} {h : ChvVector} {A : List ℕ} (mem : A ∈ sgoRows b h) :
    ∃ M, (h,M) ∈ sgoGroups b ∧ A ∈ M := by
  obtain ⟨⟨v,M⟩, hit, sub⟩ := List.mem_flatMap.mp mem
  change A ∈ (if v = h then M else []) at sub
  split at sub
  · subst v
    exact ⟨M, hit, sub⟩
  simp at sub

theorem sgo_bounds (b : Bool) : ∀ z ∈ sgoGroups b,
    (if b then 57 else 54) ≤ fmtBits z.1 ∧ fmtBits z.1 ≤ 73 := by
  cases b <;> decide +kernel

theorem sgo_low_keys : ∀ z ∈ sgoLowGroups, ∀ A ∈ z.2,
    8 ≤ A.toFinset.card ∧ (7 ∈ A ∨ 67 ∈ A ∧ 157 ∈ A) := by
  decide +kernel

/-- Each branch needs its own covering list and successful decisions
against the same table. The witness remains inside the actual choice. -/
theorem sgo_apply {n : ℕ} {S : Finset ℕ} {b : Bool}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (ha : b = true ↔ n.factorization 11 = 2)
    (blocks : List (ℕ × ℕ)) (cover : sdqCover blocks)
    (tests : ∀ z ∈ blocks, sdqBatch b (sgoRows b) z.1 z.2 = true) :
    let h := chvVector (sourceForest n S 2) 53
    (if b then 57 else 54) ≤ kdnM n S ∧ kdnM n S ≤ 73 ∧
    ∃ M, (h,M) ∈ sgoGroups b ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
      Disjoint A.toFinset (kdnOutside n S b) := by
  intro h
  have shape := (scl_equality D large cost).1
  obtain ⟨A, mem, sub, dis⟩ := sdq_complete D large shape cost ha (sgoRows b) blocks cover tests
  obtain ⟨M, hit, pick⟩ := sgo_group mem
  have bounds := sgo_bounds b _ hit
  refine ⟨?_, ?_, M, hit, A, pick, sub, dis⟩
  · rw [←(mlw_index D shape).2.1]
    exact bounds.1
  rw [←(mlw_index D shape).2.1]
  exact bounds.2

#print axioms sgo_group
#print axioms sgo_bounds
#print axioms sgo_low_keys
#print axioms sgo_apply

end FiveSeedForest
