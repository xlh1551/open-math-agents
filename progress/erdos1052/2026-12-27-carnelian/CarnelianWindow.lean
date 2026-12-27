import CarnelianRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n s q m v A B d : ℕ} {S : Finset ℕ}

theorem cne_plain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s)
    (mem : q ∈ crdOutside n S) (small : crdPower n q < 2^50) :
    q ∉ S ∧ crdPower n q = q ∧ q.Prime ∧ q%6 = 1 := by
  have out : q ∉ S := fun h => small.not_ge
    ((by decide : (2:ℕ)^50 ≤ 2^1024).trans (cne_all D large cost high q h).2)
  exact ⟨out, crl_plain D mem out⟩

theorem cne_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (high : ∀ s ∈ S.erase 11, 256 ∣ n.factorization s) :
    let T := sourceForest n S 2
    let O := crdOutside n S
    let L := O.filter fun p => crdPower n p < 2^50
    let m := padicValNat 2 n + 1 - charge T 2
    let a := aubOdd S T * ∏ p ∈ L, (crdPower n p+1)
    let b := 2^m * ∏ p ∈ L, crdPower n p
    11 ≤ m ∧ m ≤ 19 ∧ L.card+10 ≤ m ∧ L.card ≤ 9 ∧
      2048 ∣ n.factorization 11 ∧
      (∀ q ∈ L, q ∉ S ∧ crdPower n q = q ∧ q.Prime ∧ q%6 = 1) ∧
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
  have big : 10 ≤ (O \ L).card := by rw [same]; exact cne_many D large cost high
  have height : ∀ p ∈ O \ L, 2^50 ≤ crdPower n p := by
    rw [same]
    exact fun _ mem => (mem_filter.mp mem).2
  obtain ⟨lt, gap⟩ := crs_tail O L (crdPower n) sub (fun _ h => crd_pos n h)
    (Nat.two_pow_pos m) eq (card_pos.mp (by omega)) height
  obtain ⟨lo, hi⟩ : 11 ≤ m ∧ m ≤ 19 := crs_window D cost
  refine ⟨lo, hi, by omega, by omega, cne_extra D (ctn_complete D large cost high),
    ?_, lt,
    gap.trans (Nat.mul_le_mul_right _ (by omega))⟩
  intro q mem
  exact cne_plain D large cost high (mem_filter.mp mem).1 (mem_filter.mp mem).2

#print axioms cne_plain
#print axioms cne_complete

end FiveSeedForest
