import NolanaFirst

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ} {f g b M : ℕ → ℤ}


theorem nolana_late {ρ : ℤ} (α β γ ξ : ℤ) (n : ℕ)
    (prior : ∀ i<n+4, ρ^(i+1)∣ξ*ulmusCoeff α (β*ρ) γ i) :
    ρ^(n+4+1)∣ρ^2*((n+4:ℕ)+2:ℤ)*(ξ*ulmusCoeff α (β*ρ) γ (n+4)) := by
  obtain ⟨u,hu⟩ := prior n (by omega)
  obtain ⟨v,hv⟩ := prior (n+1) (by omega)
  obtain ⟨x,hx⟩ := prior (n+2) (by omega)
  obtain ⟨y,hy⟩ := prior (n+3) (by omega)
  have recu := nolana_recurrence α (β*ρ) γ n
  dsimp only at recu
  push_cast
  refine ⟨-(2*n+9)*α*ρ*y - (n+3)*(α^2+2*(β*ρ)-4*γ)*x -
     (2*n+3)*α*β*v - n*β^2*u,?_⟩
  linear_combination ρ^2*ξ*recu - ρ^2*(2*n+9)*α*hy -
    ρ^2*(n+3)*(α^2+2*(β*ρ)-4*γ)*hx - ρ^3*(2*n+3)*α*β*hv - ρ^4*n*β^2*hu

theorem nolana_third {ρ : ℤ} (α β γ ξ : ℤ)
    (prior : ∀ i<3, ρ^(i+1)∣ξ*ulmusCoeff α (β*ρ) γ i) :
    ρ^(3+1)∣ρ^2*((3:ℤ)+2)*(ξ*ulmusCoeff α (β*ρ) γ 3) := by
  obtain ⟨v,hv⟩ := prior 1 (by decide)
  obtain ⟨x,hx⟩ := prior 2 (by decide)
  have recu := ulmus_coeff α (β*ρ) γ 1
  dsimp only at recu
  simp only [ulmusStar,sum_range_succ,range_zero,sum_empty,zero_add,
    Nat.sub_zero,Nat.sub_self,ulmus_zero,one_mul,mul_one] at recu
  refine ⟨5*(-α*ρ*x+(2*γ-β*ρ)*v),?_⟩
  linear_combination 5*ρ^2*ξ*recu-5*ρ^2*α*hx+5*ρ^2*(2*γ-β*ρ)*hv

#print axioms nolana_late
#print axioms nolana_third

end FiveSeedForest
