import Teucrium53Supplier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def teuCheck (h : ChvVector) (A : List ℕ) : Bool :=
  let x := ∏ q ∈ A.toFinset, (q+1)
  decide (¬11^h.1 ∣ x ∨ ¬17^h.2.1 ∣ x ∨ ¬53^h.2.2.2.1 ∣ x)

variable {n : ℕ} {S : Finset ℕ}

theorem teu_mask {A : List ℕ} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (sub : A.toFinset ⊆ lotChosen n S) :
    teuCheck (chvVector (sourceForest n S 2) 53) A = true := by
  obtain ⟨z, sm, zr, spare⟩ := teu_spare D large sub
  have cases53 : ∀ q ∈ crlLabels 53, q % 3 = 2 → q = 11 ∨ q = 17 ∨ q = 53 := by decide
  rw [shape] at sm
  unfold teuCheck
  apply decide_eq_true
  rcases cases53 z sm zr with rfl|rfl|rfl
  · exact Or.inl spare
  · exact Or.inr (Or.inl spare)
  exact Or.inr (Or.inr spare)

/-- Retain the actual mask for all subsequent outside checks. -/
theorem teu_select {b : Bool} (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ M, (h,M) ∈ sgoGroups b ∧ ∃ A ∈ M, teuCheck h A = true ∧
      A.toFinset ⊆ lotChosen n S ∧ Disjoint A.toFinset (kdnOutside n S b) := by
  obtain ⟨_, _, _, M, row, A, pick, sub, dis⟩ := sldx_complete D large cost ha
  exact ⟨M, row, A, pick, teu_mask D large (scl_equality D large cost).1 sub, sub, dis⟩

#print axioms teu_mask
#print axioms teu_select

end FiveSeedForest
