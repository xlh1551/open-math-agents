import WisteriaMajor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem wisteria_coeff (ha : α.natAbs≤L) (hb : β.natAbs≤L^2)
    (hc : γ.natAbs≤L^2) (n : ℕ) :
    (ulmusCoeff α β γ n).natAbs≤wisteriaMajor n*L^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [ulmus_zero,wisteriaMajor]
    | 1 => simpa [ulmus_one,wisteriaMajor] using ha
    | n+2 =>
      let f := ulmusCoeff α β γ
      have high := ih (n+1) (by omega)
      have low := ih n (by omega)
      have conv := wisteria_star (f:=f) (n:=n) (L:=L) (fun i h => ih i (by omega))
      have eq := ulmus_coeff α β γ n
      dsimp only at eq
      rw [eq,wisteria_major]
      apply (Int.natAbs_add_le _ _).trans
      apply (Nat.add_le_add (le_refl _) (Int.natAbs_add_le _ _)).trans
      simp only [Int.natAbs_mul,Int.natAbs_neg]
      apply (Nat.add_le_add (Nat.mul_le_mul ha high)
        (Nat.add_le_add (Nat.mul_le_mul hc conv) (Nat.mul_le_mul hb low))).trans
      exact le_of_eq (by ring)

#print axioms wisteria_coeff

end FiveSeedForest
