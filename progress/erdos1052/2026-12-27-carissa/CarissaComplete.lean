import CarissaRatio

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem crs_complete (D : Data n S)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    let T := sourceForest n S 2
    let O := crdOutside n S
    let L := O.filter fun p => crdPower n p < 2^50
    let m := padicValNat 2 n + 1 - charge T 2
    let a := aubOdd S T * ∏ p ∈ L, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ L, crdPower n p
    11 ≤ m ∧ m ≤ 19 ∧ L.card+8 ≤ m ∧ L.card ≤ 11 ∧
      a < b ∧ (b-a)*(2^50+1) ≤ (m-L.card)*b := by
  intro T O L m a b
  obtain ⟨_, count, _, eq⟩ := crd_range D
  change O.card ≤ m at count
  have sub : L ⊆ O := filter_subset _ _
  have split := card_sdiff_add_card_eq_card sub
  have same : O \ L = O.filter fun p => 2^50 ≤ crdPower n p := by
    ext p
    simp only [L, mem_sdiff, mem_filter, not_and, not_lt]
    tauto
  have big : 8 ≤ (O \ L).card := by rw [same]; exact crs_many D cost high
  have height : ∀ p ∈ O \ L, 2^50 ≤ crdPower n p := by
    rw [same]
    exact fun _ mem => (mem_filter.mp mem).2
  obtain ⟨lt, gap⟩ := crs_tail O L (crdPower n) sub (fun _ h => crd_pos n h)
    (Nat.two_pow_pos m) eq (card_pos.mp (by omega)) height
  obtain ⟨lo, hi⟩ : 11 ≤ m ∧ m ≤ 19 := crs_window D cost
  exact ⟨lo, hi, by omega, by omega, lt,
    gap.trans (Nat.mul_le_mul_right _ (by omega))⟩

#print axioms crs_complete

end FiveSeedForest
