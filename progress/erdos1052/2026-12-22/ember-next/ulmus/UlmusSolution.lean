import UlmusEquation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_first (dv : ξ∣η)
    (eq : δ ≡ 1-α*η*δ+η^2*(γ*(δ*δ)-β*δ) [ZMOD ξ^1]) :
    δ ≡ ulmusEval η 1 (ulmusCoeff α β γ) [ZMOD ξ^1] := by
  apply eq.trans
  rw [pow_one,ulmus_next,ulmus_zero,ulmusEval,mul_zero,add_zero]
  rw [Int.modEq_iff_dvd,show 1-(1-α*η*δ+η^2*(γ*(δ*δ)-β*δ)) =
    η*(α*δ-η*(γ*(δ*δ)-β*δ)) by ring]
  exact dvd_mul_of_dvd_left dv _

theorem ulmus_solution (dv : ξ∣η)
    (eq : δ ≡ 1-α*η*δ+η^2*(γ*(δ*δ)-β*δ) [ZMOD ξ^M])
    (le : n≤M) : δ ≡ ulmusEval η n (ulmusCoeff α β γ) [ZMOD ξ^n] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hit := eq.of_dvd (pow_dvd_pow ξ le)
    match n with
    | 0 => rw [pow_zero,Int.modEq_iff_dvd];exact one_dvd _
    | 1 => exact ulmus_first dv hit
    | n+2 =>
      let b := ulmusCoeff α β γ
      have small := ih n (by omega) (by omega)
      have near := ih (n+1) (by omega) (by omega)
      have sqr := (small.mul small).trans (ulmus_product dv n b b).symm
      have second := ulmus_raise_two dv ((sqr.mul_left γ).sub (small.mul_left β))
      have fst := (Int.ModEq.refl (n:=ξ^(n+2)) 1).sub ((ulmus_raise dv near).mul_left α)
      rw [←mul_assoc,←mul_assoc α] at fst
      apply hit.trans
      rw [ulmus_eval_eq]
      exact fst.add second

#print axioms ulmus_first
#print axioms ulmus_solution

end FiveSeedForest
