import CarissaRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q m : ℕ} {S : Finset ℕ}

theorem crs_distinct {t : ℕ} (D : Data n S) (sm : s ∈ S) (tm : t ∈ S)
    (qm : q ∈ crdOutside n S) (out : q ∉ S)
    (first : q ∣ crdPower n s+1) (second : q ∣ crdPower n t+1) : s = t := by
  obtain ⟨pn, away⟩ := mem_sdiff.mp qm
  have ne : q ≠ 2 := fun h => away (mem_insert.mpr (Or.inl h))
  by_contra diff
  apply separated D (mem_sdiff.mp (crd_cover D sm)).1
    (mem_sdiff.mp (crd_cover D tm)).1 diff (Nat.prime_of_mem_primeFactors pn) ne out
  · rwa [Nat.add_comm 1]
  rwa [Nat.add_comm 1]

theorem crs_many (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    8 ≤ ((crdOutside n S).filter fun p => 2^50 ≤ crdPower n p).card := by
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
  have cover : R ∪ R.image f ⊆ ((crdOutside n S).filter fun p => 2^50 ≤ crdPower n p) := by
    intro p m
    rcases mem_union.mp m with h|h
    · exact mem_filter.mpr ⟨crd_cover D (sub h), (by decide : (2:ℕ)^50 ≤ 2^1024).trans
        (crs_height D h (high p h))⟩
    obtain ⟨s, sm, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem s sm, big s sm⟩
  have bound := card_le_card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, four] at bound
  exact bound

#print axioms crs_distinct
#print axioms crs_many

end FiveSeedForest
