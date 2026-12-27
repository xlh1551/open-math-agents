import CastorChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n A B d w : ℕ} {S J : Finset ℕ}

-- Caspia's checker subtracts ten from its charge budget. With only
-- 10-w reserved large entries, increase the budget by w at every node.
theorem ctl_gap (O : Finset ℕ) (x : ℕ → ℕ) (xp : ∀ p ∈ O, 0 < x p)
    (bp : 0 < B) (eq : A * (∏ p ∈ O, (x p + 1)) = B * ∏ p ∈ O, x p)
    (count : O.card ≤ d) (cap : d ≤ 19)
    (off : w ≤ 2) (big : 10-w ≤ (O.filter fun p => 2^50 ≤ x p).card) :
    A < B ∧ ((B-A)*(2^50+1) ≤ 19*B ∨
      ∃ q ∈ O, (∀ p ∈ O, x q ≤ x p) ∧ x q < 2^50 ∧ A*(x q+1) ≤ B*x q ∧
        ((B-A)*(2^50+1)-19*B)*(x q+1) ≤ (d+w-10)*B*(2^50+1)) := by
  let L := O.filter fun p => x p < 2^50
  have sub : L ⊆ O := filter_subset _ _
  have same : O \ L = O.filter fun p => 2^50 ≤ x p := by
    ext p
    simp only [L, mem_sdiff, mem_filter, not_and, not_lt]
    tauto
  have many : 10-w ≤ (O \ L).card := by rw [same]; exact big
  have split := card_sdiff_add_card_eq_card sub
  obtain ⟨q, mem, low⟩ := O.exists_min_image x (card_pos.mp (by omega))
  obtain ⟨ab, first, last⟩ := crd_min O x bp mem low eq
  refine ⟨ab, ?_⟩
  by_cases tall : 2^50 ≤ x q
  · exact Or.inl ((Nat.mul_le_mul_left (B-A) (Nat.succ_le_succ tall)).trans
      (last.trans (Nat.mul_le_mul_right _ (count.trans cap))))
  refine Or.inr ⟨q, mem, low, lt_of_not_ge tall, first, ?_⟩
  have high : ∀ p ∈ O \ L, 2^50 ≤ x p := by
    rw [same]
    exact fun _ h => (mem_filter.mp h).2
  obtain ⟨lt, bound⟩ := crs_tail O L x sub xp bp eq (card_pos.mp (by omega)) high
  have tail := bound.trans (Nat.mul_le_mul_right _ (show (O \ L).card ≤ 19 by omega))
  have loss := crd_loss L x (u:=x q) (fun _ m => low _ (sub m))
  have le : (∏ p ∈ L, x p) ≤ ∏ p ∈ L, (x p+1) :=
    prod_le_prod' (fun _ _ => Nat.le_succ _)
  have pos : 0 < ∏ p ∈ L, (x p+1) := prod_pos (fun _ _ => Nat.succ_pos _)
  exact (crl_estimate pos le ab lt tail loss).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

theorem ctl_many (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 3)
    (mode : (w = 2 ∧ 17 ∈ J) ∨ (w = 1 ∧ 2^50 ≤ crdPower n 17))
    (small : ∀ p ∈ J, crdPower n p < 2^50) :
    10-w ≤ ((crdOutside n S \ J).filter fun p => 2^50 ≤ crdPower n p).card := by
  let L := (crdOutside n S \ {17}).filter fun p => 2^50 ≤ crdPower n p
  let W := (crdOutside n S \ J).filter fun p => 2^50 ≤ crdPower n p
  have eight : 8 ≤ L.card := (csr_complete D large cost).2
  have incl : L ⊆ W := by
    intro p h
    obtain ⟨mem, tall⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp mem).1,
      fun m => tall.not_gt (small p m)⟩, tall⟩
  rcases mode with ⟨rfl, _⟩ | ⟨rfl, tall⟩
  · exact eight.trans (card_le_card incl)
  have first := (csr_chain D large cost).1
  have miss : 17 ∉ L := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_singleton_self _)
  have hit : 17 ∈ W := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨first, fun m => tall.not_gt (small 17 m)⟩, tall⟩
  have count := card_le_card (insert_subset hit incl)
  rw [card_insert_of_notMem miss] at count
  exact (Nat.succ_le_succ eight).trans count

#print axioms ctl_gap
#print axioms ctl_many

end FiveSeedForest
