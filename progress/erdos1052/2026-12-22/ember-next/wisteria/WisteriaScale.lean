import WisteriaCoefficient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem wisteria_scale (Q X : ℕ) (n : ℕ)
    (le : ∀ i : ℕ, i≤n → (f i).natAbs≤(g' i).natAbs*X) :
    ulmusSize Q n f≤ulmusSize Q n g'*X := by
  induction n generalizing f g' with
  | zero => exact le 0 le_rfl
  | succ n ih =>
    rw [ulmusSize,ulmusSize,add_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le 0 (by omega)))
      (ih (f:=ulmusTail f) (g':=ulmusTail g') (fun i h => le (i+1) (by omega)))

def wisteriaCost (Q n : ℕ) :=
  ulmusSize Q n (fun i => (wisteriaMajor i:ℤ))+Q^(n+1)

theorem wisteria_cost (ha : α.natAbs≤L) (hb : β.natAbs≤L^2)
    (hc : γ.natAbs≤L^2) (lp : 0<L) (n Q : ℕ) :
    ulmusSize Q n (ulmusCoeff α β γ)+Q^(n+1)≤wisteriaCost Q n*L^n := by
  unfold wisteriaCost
  rw [add_mul]
  apply Nat.add_le_add _ (Nat.le_mul_of_pos_right _ (pow_pos lp n))
  apply wisteria_scale
  intro i hi
  rw [Int.natAbs_natCast]
  exact (wisteria_coeff ha hb hc i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp hi))

#print axioms wisteria_scale
#print axioms wisteria_cost

end FiveSeedForest
