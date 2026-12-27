import CanterburyComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n A B d : ℕ} {S : Finset ℕ}

-- Sum the possible losses after clearing the product of denominators.
theorem crd_loss {u : ℕ} (T : Finset ℕ) (x : ℕ → ℕ)
    (least : ∀ p ∈ T, u ≤ x p) :
    (u+1)*(∏ p ∈ T, (x p+1)) ≤
      (u+1)*(∏ p ∈ T, x p) + T.card*(∏ p ∈ T, (x p+1)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    have bound := ih (fun q m => least q (mem_insert_of_mem m))
    have le : (∏ q ∈ T, x q) ≤ ∏ q ∈ T, (x q+1) :=
      prod_le_prod' (fun _ _ => Nat.le_succ _)
    have step := Nat.mul_le_mul (Nat.succ_le_succ (least p (mem_insert_self _ _))) le
    rw [prod_insert out, prod_insert out, card_insert_of_notMem out]
    linarith only [Nat.mul_le_mul_left (x p + 1) bound, step]

theorem crd_min {q : ℕ} (T : Finset ℕ) (x : ℕ → ℕ)
    (bp : 0 < B) (mem : q ∈ T) (least : ∀ p ∈ T, x q ≤ x p)
    (eq : A * (∏ p ∈ T, (x p + 1)) = B * ∏ p ∈ T, x p) :
    A < B ∧ A*(x q+1) ≤ B*x q ∧ (B-A)*(x q+1) ≤ T.card*B := by
  have first : A*(x q+1) ≤ B*x q := by
    rw [←mul_prod_erase T (fun p => x p+1) mem, ←mul_prod_erase T x mem,
      ←mul_assoc, ←mul_assoc] at eq
    have le : (∏ p ∈ T.erase q, x p) ≤ ∏ p ∈ T.erase q, (x p+1) :=
      prod_le_prod' (fun _ _ => Nat.le_succ _)
    apply Nat.le_of_mul_le_mul_right _ (prod_pos
      (fun p (_ : p ∈ T.erase q) => Nat.succ_pos (x p)))
    exact eq.le.trans (Nat.mul_le_mul_left _ le)
  have lt : A < B := by
    by_contra! bad
    have bound := Nat.mul_le_mul_right (x q+1) bad
    linarith only [bp, bound, first]
  refine ⟨lt, first, ?_⟩
  have cut := Nat.mul_le_mul_left B (crd_loss T x least)
  have same := congrArg (fun z : ℕ => (x q+1)*z) eq
  have diff : B-A+A = B := Nat.sub_add_cancel lt.le
  have cancel := congrArg (fun z : ℕ => z*(x q+1)*(∏ p ∈ T, (x p+1))) diff
  apply Nat.le_of_mul_le_mul_right _ (prod_pos (fun p (_ : p ∈ T) => Nat.succ_pos (x p)))
  linarith only [cut, same, cancel]

#print axioms crd_loss
#print axioms crd_min

end FiveSeedForest
