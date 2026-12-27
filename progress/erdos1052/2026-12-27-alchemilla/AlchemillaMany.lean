import AlchemillaPoint
import AlchemillaTail
import AlchemillaLarge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C J P X Y x : ℕ}

theorem alc_cover (grid : AjgGrid C x P X Y) (large : 16≤x) (J : ℕ) :
    (Icc 1 J) ×ˢ (Icc 1 J) ⊆ (alcPairs P X Y J ∪ alcBig P X Y J) ∪
      (alcMid P x J).biUnion (alcBad P X Y J) := by
  intro z hz
  by_cases co : Nat.Coprime (alcU P X z.1) (alcV P Y z.2)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,co⟩))
  obtain ⟨p,pp,du,dv⟩ := Nat.Prime.not_coprime_iff_dvd.mp co
  obtain ⟨gt,nd⟩ := alc_avoid (z:=z) grid large pp du dv
  rcases lt_or_ge J p with big|small
  · exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hz,p,pp,big,nd,du,dv⟩))
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,small⟩,pp,nd⟩,mem_filter.mpr ⟨hz,du,dv⟩⟩)

theorem alc_many (grid : AjgGrid C x P X Y) (large : 16≤x)
    (size : 4≤J) (ub : ∀ i∈Icc 1 J, alcU P X i≤J^2) :
    J^2≤2*(alcPairs P X Y J).card := by
  have low := grid.lower
  have first := alc_large (Y:=Y) (by omega : 0<P) ub
  have tail := (Nat.mul_le_mul_right _ large).trans (alc_medium P X Y x J)
  have total := (card_le_card (alc_cover grid large J)).trans (card_union_le _ _)
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,←pow_two] at total
  have pair := card_union_le (alcPairs P X Y J) (alcBig P X Y J)
  have scale : 4*J≤J^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ size
  omega

#print axioms alc_cover
#print axioms alc_many

end FiveSeedForest
