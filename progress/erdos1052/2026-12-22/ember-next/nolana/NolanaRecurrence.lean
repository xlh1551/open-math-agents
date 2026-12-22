import NolanaMoments

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}

theorem nolana_eliminate (α θ γ : ℤ) (n : ℕ) :
    let b := ulmusCoeff α θ γ
    let M := ulmusStar b b
    ((n:ℤ)+6)*M (n+2) =
       -α*(n+3)*M (n+1)-θ*n*M n+4*(n+3)*b (n+2) := by
  intro b M
  have w := nolana_weight α θ γ n
  have s := nolana_square α θ γ n
  dsimp only at w s
  unfold M b
  linear_combination 4*((n:ℤ)+3)*s-w

theorem nolana_recurrence (α θ γ : ℤ) (n : ℕ) :
    let b := ulmusCoeff α θ γ
    ((n:ℤ)+6)*b (n+4) =
      -(2*n+9)*α*b (n+3) - (n+3)*(α^2+2*θ-4*γ)*b (n+2) -
        (2*n+3)*α*θ*b (n+1) - n*θ^2*b n := by
  intro b
  have e := nolana_eliminate α θ γ n
  have z := ulmus_coeff α θ γ n
  have a := ulmus_coeff α θ γ (n+1)
  have c := ulmus_coeff α θ γ (n+2)
  dsimp only at e z a c
  unfold b
  linear_combination γ*e+((n:ℤ)+6)*c+α*(n+3)*a+θ*n*z

#print axioms nolana_eliminate
#print axioms nolana_recurrence

end FiveSeedForest
