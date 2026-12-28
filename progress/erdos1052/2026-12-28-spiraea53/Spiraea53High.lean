import Spiraea53Tests

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

/-- The mask is passed unchanged to the verified 22000 prefix search.
The final test uses zero fuel for additional least-prime steps. -/
theorem sprx_high (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2) :
    let h := chvVector (sourceForest n S 2) 53
    58 ≤ kdnM n S ∧ kdnM n S ≤ 73 ∧
      (h.1 = 3 → (h,kdnM n S) ∈ sprxPairs) ∧
      (kdnM n S = 73 → h = (0,0,3,5,5)) := by
  intro h
  have discardGroup (G W : List SliEntry)
      (actual : ∃ M, (h,M) ∈ G ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
        Disjoint A.toFinset (kdnOutside n S false))
      (cover : ∀ z ∈ G, z.1.1 ≤ 3 →
        sprxHigh z.1 ∨ ∀ A ∈ z.2, ∃ y ∈ W, y.1 = z.1 ∧ A ∈ y.2)
      (ready : ∀ z ∈ W, sliReady z)
      (checks : ∀ z ∈ W, paeCheck paePlain 0 false z.1 z.2 = true) : sprxHigh h := by
    obtain ⟨M, hit, A, pick, _, dis⟩ := actual
    have upper : h.1 ≤ 3 := sli_complete D large cost
    rcases cover (h,M) hit upper with result|reject
    · exact result
    obtain ⟨y, mem, same, listed⟩ := reject A pick
    have eq : y.1 = h := same
    have ok : sliReady (h,y.2) := by
      rw [←eq]
      exact ready y mem
    have test : paeCheck paePlain 0 false h y.2 = true := by
      rw [←eq]
      exact checks y mem
    exact (sli_reject (A := A) (M := y.2) (more := paePlain) (f := 0)
      D large cost ne listed dis ok pae_plain test).elim
  have valid := discardGroup sgoHighGroups sprxCases
    (sldx_high D large cost ne).2.2 sprx_cover sprx_ready sprx_checks
  have bits : fmtBits h = kdnM n S := (mlw_index D (scl_equality D large cost).1).2.1
  unfold sprxHigh at valid
  rw [bits] at valid
  exact valid

#print axioms sprx_high

end FiveSeedForest
