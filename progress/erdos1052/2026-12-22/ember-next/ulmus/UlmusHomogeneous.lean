import UlmusSolution

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def ulmusH (ρ ξ : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => ρ^(n+1)*f 0 + ξ*ulmusH ρ ξ n (ulmusTail f)

theorem ulmus_homogeneous {ρ μ : ℤ} (eq : ρ*η ≡ ξ [ZMOD μ]) (n : ℕ) (f : ℕ → ℤ) :
    ρ^n*ulmusEval η (n+1) f ≡ ulmusH ρ ξ n f [ZMOD μ] := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero,one_mul,ulmus_next,ulmusEval,mul_zero,add_zero,ulmusH]
  | succ n ih =>
    rw [ulmus_next,ulmusH,mul_add]
    rw [show ρ^(n+1)*(η*ulmusEval η (n+1) (ulmusTail f))=
      ρ*η*(ρ^n*ulmusEval η (n+1) (ulmusTail f)) by rw [pow_succ];ring]
    exact (eq.mul (ih (ulmusTail f))).add_left _

#print axioms ulmus_homogeneous

end FiveSeedForest
