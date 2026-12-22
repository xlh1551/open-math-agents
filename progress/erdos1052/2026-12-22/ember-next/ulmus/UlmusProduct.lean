import UlmusHorner

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_star_tail (f g : ℕ → ℤ) :
    ulmusTail (ulmusStar f g) =
      fun i => f 0*ulmusTail g i + 1*ulmusStar (ulmusTail f) g i := by
  funext n
  unfold ulmusTail ulmusStar
  rw [sum_range_succ',one_mul,add_comm]
  simp

theorem ulmus_star_eval (η : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    ulmusEval η (n+1) (ulmusStar f g) =
      f 0*ulmusEval η (n+1) g + η*ulmusEval η n (ulmusStar (ulmusTail f) g) := by
  rw [ulmusEval,ulmus_star_tail,ulmus_linear,ulmus_next η n g]
  rw [show ulmusStar f g 0=f 0*g 0 by simp [ulmusStar]]
  ring

theorem ulmus_product (dv : ξ∣η) (n : ℕ) (f g : ℕ → ℤ) :
    ulmusEval η n (ulmusStar f g) ≡ ulmusEval η n f*ulmusEval η n g [ZMOD ξ^n] := by
  induction n generalizing f with
  | zero => simp [ulmusEval,Int.ModEq]
  | succ n ih =>
    have aux := (ih (ulmusTail f)).trans ((ulmus_cut dv n g).symm.mul_left _)
    rw [ulmus_star_eval,ulmus_next η n f,add_mul,mul_assoc η]
    exact (ulmus_raise dv aux).add_left _

#print axioms ulmus_star_tail
#print axioms ulmus_star_eval
#print axioms ulmus_product

end FiveSeedForest
