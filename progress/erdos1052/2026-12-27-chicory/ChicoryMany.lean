import ChicoryRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {R : Finset ℕ} {a b : Bool} {p : ℕ}

theorem chc_many (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4)
    (sub : R ⊆ S)
    (height : ∀ s ∈ R, 256 ∣ n.factorization s ∧ 2^1025 ≤ crdPower n s) :
    R.card + R.card ≤
      ((crdOutside n S).filter fun p => 2^50 ≤ crdPower n p).card := by
  choose! f mem out big hit using
    fun s (sm : s ∈ R) => chc_root D cost (sub sm) (height s sm).1 (height s sm).2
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
      ((crdOutside n S).filter fun p => 2^50 ≤ crdPower n p) := by
    intro p m
    rcases mem_union.mp m with h|h
    · exact mem_filter.mpr ⟨crd_cover D (sub h), (by decide : (2:ℕ)^50 ≤ 2^1025).trans
        (height p h).2⟩
    obtain ⟨s, sm, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem s sm, big s sm⟩
  have bound := card_le_card cover
  rw [card_union_of_disjoint dis, card_image_of_injOn inj] at bound
  exact bound


-- The two exception flags record the failures of extra divisibility.
def chcHigh (S : Finset ℕ) (a b : Bool) : Finset ℕ :=
  S.filter fun p => (p = 11 → a = false) ∧ (p = 17 → b = false)

def chcOff (a b : Bool) : ℕ :=
  (if a then 2 else 0) + (if b then 2 else 0)

theorem chc_high (D : Data n S)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) (pm : p ∈ chcHigh S a b) :
    256 ∣ n.factorization p ∧ 2^1025 ≤ crdPower n p := by
  obtain ⟨sm, h11, h17⟩ := mem_filter.mp pm
  by_cases eq : p = 11
  · subst p
    apply chc_eleven D
    by_contra bad
    exact Bool.noConfusion ((h11 rfl).symm.trans (ha.mpr bad))
  have mem := mem_erase.mpr ⟨eq, sm⟩
  have high : 256 ∣ n.factorization p := by
    by_cases hit : p = 17
    · subst p
      apply cst_17 D sm
      by_contra bad
      exact Bool.noConfusion ((h17 rfl).symm.trans (hb.mpr bad))
    exact cst_high D p (mem_erase.mpr ⟨hit, mem⟩)
  exact ⟨high, chc_height D mem high⟩

theorem chc_slots (D : Data n S) (cost : oddCost S (sourceForest n S 2) = 4)
    (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (hb : b = true ↔ ¬8 ∣ n.factorization 17) :
    10 - chcOff a b ≤ ((crdOutside n S).filter fun q => 2^50 ≤ crdPower n q).card := by
  have eq : 10 - chcOff a b = (chcHigh S a b).card + (chcHigh S a b).card := by
    rcases D.shape with e|e <;> rw [e] <;> cases a <;> cases b <;> decide
  rw [eq]
  exact chc_many D cost (filter_subset _ _) (fun _ pm => chc_high D ha hb pm)

#print axioms chc_many
#print axioms chc_high
#print axioms chc_slots

end FiveSeedForest
