import CastaneaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p : ℕ} {S R : Finset ℕ}

-- Each chosen high base and one ordinary factor of its shift are large.
-- Keep all unchosen repeated bases out of the resulting set.
theorem csr_many (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3)
    (sub : R ⊆ S)
    (height : ∀ s ∈ R, 256 ∣ n.factorization s ∧ 2^1024 ≤ crdPower n s) :
    R.card + R.card ≤
      ((crdOutside n S \ (S \ R)).filter fun p => 2^50 ≤ crdPower n p).card := by
  choose! f mem out big hit using
    fun s (sm : s ∈ R) => cne_root D cost (sub sm) (height s sm).1 (height s sm).2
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
  have cover : R ∪ R.image f ⊆
      ((crdOutside n S \ (S \ R)).filter fun p => 2^50 ≤ crdPower n p) := by
    intro p m
    rcases mem_union.mp m with h|h
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨crd_cover D (sub h),
        fun bad => (mem_sdiff.mp bad).2 h⟩, (by decide : (2:ℕ)^50 ≤ 2^1024).trans
        (height p h).2⟩
    obtain ⟨s, sm, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem s sm,
      fun bad => out s sm (mem_sdiff.mp bad).1⟩, big s sm⟩
  have bound := card_le_card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn inj] at bound
  exact bound

theorem csr_high (D : Data n S) (pm : p ∈ (S.erase 11).erase 17) :
    256 ∣ n.factorization p ∧ 2^1024 ≤ crdPower n p :=
  ⟨cst_high D p pm, crs_height D (mem_erase.mp pm).2 (cst_high D p pm)⟩

theorem csr_six (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3) :
    6 ≤ ((crdOutside n S \ {11,17}).filter fun p => 2^50 ≤ crdPower n p).card := by
  let R := (S.erase 11).erase 17
  have sub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have facts : R.card = 3 ∧ S \ R = {11,17} := by
    unfold R
    rcases D.shape with e|e <;> rw [e] <;> decide
  have count := csr_many D cost sub (fun _ h => csr_high D h)
  rw [facts.1, facts.2] at count
  exact count

#print axioms csr_many
#print axioms csr_high
#print axioms csr_six

end FiveSeedForest
