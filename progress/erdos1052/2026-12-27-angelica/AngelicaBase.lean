import AnemoneComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def aglSet (R r J : ℕ) : Finset (ℕ×ℕ) :=
  ambSet R r J \ anmHeavy (16*R) r J

theorem agl_sub (R r J : ℕ) : aglSet R r J⊆ambSet R r J :=
  sdiff_subset

theorem agl_many {R r J : ℕ} (large : 2^21≤Nat.log 2 r) (size : 2^(64*r)≤J)
    (mass : J^2≤20*(ambSet R r J).card) :
    J^2≤40*(aglSet R r J).card := by
  have heavy := anm_heavy (16*R) large size
  have cover : ambSet R r J ⊆ aglSet R r J ∪ anmHeavy (16*R) r J := by
    intro z hz
    by_cases h : z∈anmHeavy (16*R) r J
    · exact mem_union.mpr (Or.inr h)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hz,h⟩))
  have count := (card_le_card cover).trans (card_union_le _ _)
  omega

#print axioms agl_sub
#print axioms agl_many

end FiveSeedForest
