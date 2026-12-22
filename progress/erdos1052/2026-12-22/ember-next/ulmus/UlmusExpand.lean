import UlmusSubstitute

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_choose (odd : Odd Q) (w m : ℕ) :
    ∃ η : ℤ, (2:ℤ)^w∣η ∧ Q*η ≡ (2:ℤ)^w [ZMOD ((2:ℤ)^w)^m] := by
  have co := ((Nat.coprime_two_right.mpr odd).pow_right w).pow_right m
  obtain ⟨z,_,inv⟩ := Nat.exists_mul_mod_eq_of_coprime 1 co (by positivity)
  have md := Int.natCast_modEq_iff.mpr (show Q*z ≡ 1 [MOD (2^w)^m] from inv)
  push_cast at md
  refine ⟨(2:ℤ)^w*z,dvd_mul_right _ _,?_⟩
  rw [mul_left_comm]
  simpa only [mul_one] using md.mul_left ((2:ℤ)^w)

theorem ulmus_expand (odd : Odd Q) (w n : ℕ)
    (quad : ((Q:ℤ)+α*2^w+β*(2^w)^2)*δ ≡ 1+γ*(2^w)^2*δ^2 [ZMOD ((2:ℤ)^w)^(n+1)]) :
    (Q:ℤ)^(n+1)*δ ≡ ulmusH Q (2^w) n (ulmusCoeff α (β*Q) γ) [ZMOD ((2:ℤ)^w)^(n+1)] := by
  obtain ⟨η,dv,eq⟩ := ulmus_choose odd w (n+1)
  exact ulmus_horner n dv eq quad

#print axioms ulmus_choose
#print axioms ulmus_expand

end FiveSeedForest
