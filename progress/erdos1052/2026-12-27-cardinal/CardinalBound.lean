import CardinalMin

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n A B d : ℕ} {S : Finset ℕ}

-- At the minimum the next denominator is B*x q ≤ d*B^2.
-- Multiplying by d gives an exact squaring step.
theorem crd_bound (T : Finset ℕ) (x : ℕ → ℕ)
    (xp : ∀ p ∈ T, 0 < x p) (bp : 0 < B) (_dp : 1 ≤ d) (count : T.card ≤ d)
    (eq : A * (∏ p ∈ T, (x p + 1)) = B * ∏ p ∈ T, x p) :
    d*B*(∏ p ∈ T, x p) ≤ (d*B)^(2^T.card) := by
  induction T using Finset.strongInductionOn generalizing A B with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with nil|ne
    · simp [nil]
    obtain ⟨q, mq, least⟩ := T.exists_min_image x ne
    obtain ⟨lt, _, gap⟩ := crd_min T x bp mq least eq
    have size : x q ≤ d*B := calc
      _ ≤ x q+1 := Nat.le_succ _
      _ ≤ (B-A)*(x q+1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ T.card*B := gap
      _ ≤ _ := Nat.mul_le_mul_right _ count
    have step : d*(B*x q) ≤ (d*B)^2 := by
      rw [←mul_assoc, sq]
      exact Nat.mul_le_mul_left _ size
    have smaller : A*(x q+1)*(∏ p ∈ T.erase q, (x p+1)) =
        B*x q*∏ p ∈ T.erase q, x p := by
      rw [mul_assoc, mul_assoc B, mul_prod_erase T (fun p => x p+1) mq,
        mul_prod_erase T x mq]
      exact eq
    have next := ih (T.erase q) (erase_ssubset mq)
      (fun p m => xp p (mem_of_mem_erase m)) (Nat.mul_pos bp (xp q mq))
      ((card_le_card (erase_subset q T)).trans count) smaller
    calc
      _ = d*(B*x q)*(∏ p ∈ T.erase q, x p) := by
        rw [←mul_prod_erase T x mq]
        ring
      _ ≤ (d*(B*x q))^(2^(T.erase q).card) := next
      _ ≤ ((d*B)^2)^(2^(T.erase q).card) := Nat.pow_le_pow_left step _
      _ = _ := by rw [←pow_mul, ←pow_succ', card_erase_add_one mq]

#print axioms crd_bound

end FiveSeedForest
