import CarnationOutside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n p q m v A B k w h x r s : ℕ} {S : Finset ℕ}

-- The eight reserved terms all have bases different from 11.
-- The prefix can thus include 11 even when its power exceeds the cutoff.
theorem ctn_prefix {J : Finset ℕ} (D : Data n S)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (sub : J ⊆ crdOutside n S) (eleven : 11 ∈ J)
    (small : ∀ p ∈ J, p ≠ 11 → crdPower n p < 2^50)
    (pay : 2^v ∣ ∏ p ∈ J, (crdPower n p+1))
    (floor : w = 7 ∨ (w = 31 ∧ 7 ∉ crdOutside n S)) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    let a := aubOdd S T * ∏ p ∈ J, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ J, crdPower n p
    v+8 ≤ m ∧ CtnGap a b (m-v-8) w := by
  intro T m a b
  let W := crdOutside n S \ J
  have count : v+W.card ≤ m := crl_budget D sub pay
  have cap : m ≤ 19 := crs_three D cost
  have many : 8 ≤ (W.filter fun p => 2^50 ≤ crdPower n p).card := by
    apply (crl_many D cost high).trans
    apply card_le_card
    intro p pm
    obtain ⟨h, ge⟩ := mem_filter.mp pm
    obtain ⟨ne, po⟩ := mem_erase.mp h
    have out : p ∉ J := fun pj => ge.not_gt (small p pj ne)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨po, out⟩, ge⟩
  have room := many.trans (card_le_card (filter_subset _ _))
  obtain ⟨pos, eq⟩ := crl_prefix D sub
  obtain ⟨lt, next⟩ := crl_gap W (crdPower n)
    (fun p h => crd_pos n (mem_sdiff.mp h).1) pos eq
    (show W.card ≤ m-v by omega) (by omega) many
  refine ⟨by omega, lt, ?_⟩
  rcases next with near | ⟨q, mem, _, below, left, right⟩
  · exact Or.inl near
  have ne : q ≠ 11 := fun h => (mem_sdiff.mp mem).2 (h.symm ▸ eleven)
  obtain ⟨lo, hi⟩ := ctn_floor D high (mem_sdiff.mp mem).1 ne below
  refine Or.inr ⟨crdPower n q, ?_, left, right⟩
  rcases floor with rfl | ⟨rfl, miss⟩
  · exact lo
  exact hi miss

#print axioms ctn_prefix

end FiveSeedForest
