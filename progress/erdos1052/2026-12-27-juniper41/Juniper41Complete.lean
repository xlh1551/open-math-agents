import Juniper41Start

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Every affordable pair of leading coordinates occurs in a tested block. -/
def jnpCover (blocks : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p ∈ List.range 14, ∀ q ∈ List.range (14-p),
    ∃ z ∈ blocks, z.1 = p ∧ z.2.1 ≤ q ∧ q ≤ z.2.2

instance jnpCoverDec (blocks : List (ℕ × ℕ × ℕ)) : Decidable (jnpCover blocks) := by
  unfold jnpCover
  infer_instance

theorem jnp_empty (blocks : List (ℕ × ℕ × ℕ)) (cover : jnpCover blocks)
    (tests : ∀ z ∈ blocks, jnpBatch z.1 z.2.1 z.2.2 = true) :
    ∀ v G, ¬ixbRoot v G := by
  rintro ⟨p,q,r,s,t⟩ G ok
  have cost := ok.1
  simp only [ibsTotal] at cost
  have hp : p ∈ List.range 14 := List.mem_range.mpr (by omega)
  have hq : q ∈ List.range (14-p) := List.mem_range.mpr (by omega)
  obtain ⟨z, hit, eq, lo, hi⟩ := cover p hp q hq
  have test := tests z hit
  rw [eq] at test
  exact jnp_start (jnp_batch test lo hi ok.1) ok

theorem jnp_complete {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 41)
    (blocks : List (ℕ × ℕ × ℕ)) (cover : jnpCover blocks)
    (tests : ∀ z ∈ blocks, jnpBatch z.1 z.2.1 z.2.2 = true) :
    14 ≤ oddCost S (sourceForest n S 2) :=
  ixb_complete D large shape (jnp_empty blocks cover tests)

#print axioms jnp_empty
#print axioms jnp_complete

end FiveSeedForest
