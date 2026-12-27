import GypsophilaStart

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Every affordable pair of leading coordinates occurs in a tested block. -/
def gypCover (blocks : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p ∈ List.range 23, ∀ q ∈ List.range (23-p),
    ∃ z ∈ blocks, z.1 = p ∧ z.2.1 ≤ q ∧ q ≤ z.2.2

instance gypCoverDec (blocks : List (ℕ × ℕ × ℕ)) : Decidable (gypCover blocks) := by
  unfold gypCover
  infer_instance

theorem gyp_empty (blocks : List (ℕ × ℕ × ℕ)) (cover : gypCover blocks)
    (tests : ∀ z ∈ blocks, gypBatch z.1 z.2.1 z.2.2 = true) :
    ∀ v G, ¬gznRoot v G := by
  rintro ⟨p,q,r,s,t⟩ G ok
  have cost := ok.1
  simp only [fmtTotal] at cost
  have hp : p ∈ List.range 23 := List.mem_range.mpr (by omega)
  have hq : q ∈ List.range (23-p) := List.mem_range.mpr (by omega)
  obtain ⟨z, hit, eq, lo, hi⟩ := cover p hp q hq
  have test := tests z hit
  rw [eq] at test
  exact gyp_start (gyp_batch test lo hi ok.1) ok

theorem gyp_complete {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ne : n.factorization 11 ≠ 2) (bad : ¬4 ∣ n.factorization 11)
    (blocks : List (ℕ × ℕ × ℕ)) (cover : gypCover blocks)
    (tests : ∀ z ∈ blocks, gypBatch z.1 z.2.1 z.2.2 = true) :
    23 ≤ oddCost S (sourceForest n S 2) :=
  gzn_complete D large shape ne bad (gyp_empty blocks cover tests)

#print axioms gyp_empty
#print axioms gyp_complete

end FiveSeedForest
