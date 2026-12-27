import CarnelianBridge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n s q m v A B d : ℕ} {S : Finset ℕ}

-- Apply the Carissa root estimate to all five repeated bases.
theorem cne_root (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 3)
    (sm : s ∈ S) (high : 256 ∣ n.factorization s)
    (height : 2^1024 ≤ crdPower n s) :
    ∃ q ∈ crdOutside n S, q ∉ S ∧ 2^50 ≤ crdPower n q ∧ q ∣ crdPower n s+1 := by
  let O := crdOutside n S
  let F := crdPower n s+1
  let m := padicValNat 2 n+1-charge (sourceForest n S 2) 2
  let L := O.filter fun p => p ∣ F
  have pr (p : ℕ) (pm : p ∈ O) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp pm).1
  obtain ⟨sub, count, _, eq⟩ := crd_range D
  have cap : m ≤ 19 := crs_three D cost
  have bound : L.card ≤ 19 :=
    (card_le_card (show L ⊆ O from filter_subset _ _)).trans (count.trans cap)
  have div : F ∣ 2^m * ∏ p ∈ O, crdPower n p := by
    rw [←eq]
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun p => crdPower n p+1) (sub sm)) _
  have hit : F ∣ 2^m * ∏ p ∈ L, crdPower n p := crs_supply O pr div
  by_contra! bad
  have small (p : ℕ) (pm : p ∈ L) : crdPower n p ≤ 2^50 := by
    obtain ⟨po, ph⟩ := mem_filter.mp pm
    have out : p ∉ S := fun ps => crs_avoid D high ps ph
    exact le_of_not_gt (fun gt => bad p po out gt.le ph)
  have low : 2^1024 < F := Nat.lt_succ_of_le height
  have nz : 0 < ∏ p ∈ L, crdPower n p :=
    prod_pos (fun _ pm => crd_pos n (mem_filter.mp pm).1)
  have limit : (∏ p ∈ L, crdPower n p) ≤ (2^50)^19 := calc
    _ ≤ ∏ _p ∈ L, (2:ℕ)^50 := prod_le_prod' small
    _ = (2^50)^L.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) bound
  have up := (Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos m) nz) hit).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) cap) limit)
  exact low.not_ge (up.trans (by decide))

theorem cne_many (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    10 ≤ ((crdOutside n S).filter fun p => 2^50 ≤ crdPower n p).card := by
  have height := cne_all D large cost high
  have five : S.card = 5 := by
    rcases D.shape with h|h <;> rw [h] <;> decide
  choose! f mem out big hit using
    fun s (sm : s ∈ S) => cne_root D cost sm (height s sm).1 (height s sm).2
  have inj : Set.InjOn f ↑S := by
    intro s sm t tm eq
    apply crs_distinct D sm tm (mem s sm) (out s sm) (hit s sm)
    rw [eq]
    exact hit t tm
  have dis : Disjoint S (S.image f) := by
    apply disjoint_left.mpr
    intro p pm here
    obtain ⟨s, sm, rfl⟩ := mem_image.mp here
    exact out s sm pm
  have cover : S ∪ S.image f ⊆ ((crdOutside n S).filter fun p => 2^50 ≤ crdPower n p) := by
    intro p m
    rcases mem_union.mp m with h|h
    · exact mem_filter.mpr ⟨crd_cover D h, (by decide : (2:ℕ)^50 ≤ 2^1024).trans
        (height p h).2⟩
    obtain ⟨s, sm, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem s sm, big s sm⟩
  have bound := card_le_card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn inj, five] at bound
  exact bound

#print axioms cne_root
#print axioms cne_many

end FiveSeedForest
