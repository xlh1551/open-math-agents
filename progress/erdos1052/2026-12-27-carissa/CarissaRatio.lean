import CarissaMany

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem crs_tail {A B : ℕ} (O L : Finset ℕ) (x : ℕ → ℕ)
    (sub : L ⊆ O) (xp : ∀ p ∈ O, 0 < x p) (bp : 0 < B)
    (eq : A * (∏ p ∈ O, (x p + 1)) = B * ∏ p ∈ O, x p)
    (ne : (O \ L).Nonempty) (high : ∀ p ∈ O \ L, 2^50 ≤ x p) :
    let a := A * ∏ p ∈ L, (x p+1)
    let b := B * ∏ p ∈ L, x p
    a < b ∧ (b-a)*(2^50+1) ≤ (O \ L).card*b := by
  intro a b
  have split : a * (∏ p ∈ O \ L, (x p+1)) = b * ∏ p ∈ O \ L, x p := by
    unfold a b
    rw [mul_assoc, mul_assoc B, mul_comm (∏ p ∈ L, (x p+1)), mul_comm (∏ p ∈ L, x p),
      prod_sdiff sub, prod_sdiff sub]
    exact eq
  have pos : 0 < b := Nat.mul_pos bp (prod_pos (fun p m => xp p (sub m)))
  obtain ⟨q, mem, low⟩ := (O \ L).exists_min_image x ne
  obtain ⟨lt, _, bound⟩ := crd_min (O \ L) x pos mem low split
  exact ⟨lt, (Nat.mul_le_mul_left _ (Nat.succ_le_succ (high q mem))).trans bound⟩

#print axioms crs_tail

end FiveSeedForest
