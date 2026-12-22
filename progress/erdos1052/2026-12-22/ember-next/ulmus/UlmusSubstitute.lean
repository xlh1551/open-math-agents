import UlmusHomogeneous

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_substitute {ρ μ : ℤ} (eq : ρ*η ≡ ξ [ZMOD μ])
    (quad : (ρ+α*ξ+β*ξ^2)*δ ≡ 1+γ*ξ^2*δ^2 [ZMOD μ]) :
    ρ*δ ≡ 1-α*η*(ρ*δ)+η^2*(γ*((ρ*δ)*(ρ*δ))-β*ρ*(ρ*δ)) [ZMOD μ] := by
  have aux := quad.sub_right ((α*ξ+β*ξ^2)*δ)
  rw [show (ρ+α*ξ+β*ξ^2)*δ-(α*ξ+β*ξ^2)*δ=ρ*δ by ring,
    show 1+γ*ξ^2*δ^2-(α*ξ+β*ξ^2)*δ=1-α*ξ*δ+ξ^2*(γ*δ^2-β*δ) by ring] at aux
  apply aux.trans
  have step := (((eq.symm.mul_left α).mul_right δ).sub_left 1).add
    ((eq.symm.pow 2).mul_right (γ*δ^2-β*δ))
  convert step using 1
  ring

theorem ulmus_horner {ρ : ℤ} (n : ℕ) (dvd : ξ∣η)
    (eq : ρ*η ≡ ξ [ZMOD ξ^(n+1)])
    (quad : (ρ+α*ξ+β*ξ^2)*δ ≡ 1+γ*ξ^2*δ^2 [ZMOD ξ^(n+1)]) :
    ρ^(n+1)*δ ≡ ulmusH ρ ξ n (ulmusCoeff α (β*ρ) γ) [ZMOD ξ^(n+1)] := by
  have aux := (ulmus_solution dvd (ulmus_substitute eq quad) le_rfl).mul_left (ρ^n)
  rw [←mul_assoc,←pow_succ] at aux
  exact aux.trans (ulmus_homogeneous eq n _)

#print axioms ulmus_substitute
#print axioms ulmus_horner

end FiveSeedForest
