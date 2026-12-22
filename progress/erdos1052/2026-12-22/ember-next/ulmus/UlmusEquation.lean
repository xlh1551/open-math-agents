import UlmusSeries

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_eval_eq (α β γ η : ℤ) (n : ℕ) :
    let b := ulmusCoeff α β γ
    ulmusEval η (n+2) b =
      1-α*η*ulmusEval η (n+1) b +
      η^2*(γ*ulmusEval η n (ulmusStar b b)-β*ulmusEval η n b) := by
  intro b
  have tail : ulmusTail (ulmusTail b)=
      fun i => (-α)*ulmusTail b i+1*(γ*ulmusStar b b i+(-β)*b i) := by
    funext i
    rw [one_mul]
    exact ulmus_coeff α β γ i
  have one : ulmusTail b 0= -α := ulmus_one α β γ
  have zero : b 0=1 := ulmus_zero α β γ
  rw [ulmus_next η (n+1) b,ulmus_next η n (ulmusTail b),ulmus_next η n b,
    zero,one,tail,ulmus_linear,ulmus_linear]
  ring

theorem ulmus_raise_two (dv : ξ∣η) (md : α ≡ β [ZMOD ξ^n]) :
    η^2*α ≡ η^2*β [ZMOD ξ^(n+2)] := by
  rw [sq,mul_assoc,mul_assoc]
  exact ulmus_raise dv (ulmus_raise dv md)

#print axioms ulmus_eval_eq
#print axioms ulmus_raise_two

end FiveSeedForest
