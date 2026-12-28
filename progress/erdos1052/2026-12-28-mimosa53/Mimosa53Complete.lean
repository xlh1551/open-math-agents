import Mimosa53Start

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Each affordable triple is included in at least one tested interval. -/
def mmxCover (blocks : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ List.range 13, ∀ q ∈ List.range (13-p), ∀ r ∈ List.range (13-p-q),
    ∃ z ∈ blocks, z.1 ≤ 169*p+13*q+r ∧ 169*p+13*q+r ≤ z.2

instance mmxCoverDec (blocks : List (ℕ × ℕ)) : Decidable (mmxCover blocks) := by
  unfold mmxCover
  infer_instance

theorem mmx_cover (b : Bool) (blocks : List (ℕ × ℕ)) (cover : mmxCover blocks)
    (tests : ∀ z ∈ blocks, mmxBatch b z.1 z.2 = true) :
    ∀ h G P, mrgRoot b P G h → ∃ A ∈ mmxMasks b h, A.toFinset ⊆ P := by
  rintro ⟨p,q,r,s,t⟩ G P root
  have cost := root.1
  simp only [fmtTotal] at cost
  have hp : p ∈ List.range 13 := List.mem_range.mpr (by omega)
  have hq : q ∈ List.range (13-p) := List.mem_range.mpr (by omega)
  have hr : r ∈ List.range (13-p-q) := List.mem_range.mpr (by omega)
  obtain ⟨z, hit, left, right⟩ := cover p hp q hq r hr
  exact mmx_start (mmx_batch (tests z hit) left right root.1) root

/-- The outside proof may consume a whole group at once. The vector
in that group is the actual vector of the binary source forest. -/
theorem mmx_complete {n : ℕ} {S : Finset ℕ} {b : Bool}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2)
    (blocks : List (ℕ × ℕ)) (cover : mmxCover blocks)
    (tests : ∀ z ∈ blocks, mmxBatch b z.1 z.2 = true) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∃ A ∈ M, Disjoint A.toFinset (kdnOutside n S b) := by
  obtain ⟨A, mem, sep⟩ := mrg_complete D large shape cost ha (mmxMasks b)
    (mmx_cover b blocks cover tests)
  obtain ⟨M, hit, sub⟩ := mmx_group mem
  exact ⟨M, hit, A, sub, sep⟩

#print axioms mmx_cover
#print axioms mmx_complete

end FiveSeedForest
