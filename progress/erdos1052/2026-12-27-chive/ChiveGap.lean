import ChiveStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

variable {A B d w : ℕ}

theorem chi_estimate (O : Finset ℕ) (x : ℕ → ℕ) (xp : ∀ p ∈ O, 0 < x p)
    (bp : 0 < B) (eq : A * (∏ p ∈ O, (x p + 1)) = B * ∏ p ∈ O, x p)
    (count : O.card ≤ d) (cap : d ≤ 26)
    (off : w ≤ 4) (big : 10-w ≤ (O.filter fun p => 2^50 ≤ x p).card) :
    A < B ∧ ((B-A)*(2^50+1) ≤ 26*B ∨
      ∃ q ∈ O, (∀ p ∈ O, x q ≤ x p) ∧ x q < 2^50 ∧ A*(x q+1) ≤ B*x q ∧
        ((B-A)*(2^50+1)-26*B)*(x q+1) ≤ (d+w-10)*B*(2^50+1)) := by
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
  have tail := bound.trans (Nat.mul_le_mul_right _ (show (O \ L).card ≤ 26 by omega))
  have loss := crd_loss L x (u:=x q) (fun _ m => low _ (sub m))
  have le : (∏ p ∈ L, x p) ≤ ∏ p ∈ L, (x p+1) :=
    prod_le_prod' (fun _ _ => Nat.le_succ _)
  have pos : 0 < ∏ p ∈ L, (x p+1) := prod_pos (fun _ _ => Nat.succ_pos _)
  exact (crl_estimate pos le ab lt tail loss).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

#print axioms chi_estimate

end FiveSeedForest
