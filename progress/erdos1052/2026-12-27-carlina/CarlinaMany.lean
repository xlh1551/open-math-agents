import CarlinaPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem crl_many (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    8 ≤ (((crdOutside n S).erase 11).filter fun p => 2^50 ≤ crdPower n p).card := by
  let R := S.erase 11
  have four : R.card = 4 := by
    unfold R
    rcases D.shape with h|h <;> rw [h] <;> decide
  have sub : R ⊆ S := erase_subset _ _
  choose! f mem out big hit using
    fun s (sm : s ∈ R) => crs_root D cost sm (high s sm)
  have inj : Set.InjOn f ↑R := by
    intro s sm t tm eq
    apply crs_distinct D (sub sm) (sub tm) (mem s sm) (out s sm) (hit s sm)
    rw [eq]
    exact hit t tm
  have dis : Disjoint R (R.image f) := by
    apply disjoint_left.mpr
    intro p pm here
    obtain ⟨s, sm, rfl⟩ := mem_image.mp here
    exact out s sm (sub pm)
  have cover : R ∪ R.image f ⊆ (((crdOutside n S).erase 11).filter fun p => 2^50 ≤ crdPower n p) := by
    intro p m
    rcases mem_union.mp m with h|h
    · exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp h).1, crd_cover D (sub h)⟩, (by decide : (2:ℕ)^50 ≤ 2^1024).trans
        (crs_height D h (high p h))⟩
    obtain ⟨s, sm, rfl⟩ := mem_image.mp h
    have eleven : 11 ∈ S := by rcases D.shape with eq|eq <;> rw [eq] <;> simp
    have ne : f s ≠ 11 := fun eq => out s sm (eq.symm ▸ eleven)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, mem s sm⟩, big s sm⟩
  have bound := card_le_card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, four] at bound
  exact bound

#print axioms crl_many

end FiveSeedForest
