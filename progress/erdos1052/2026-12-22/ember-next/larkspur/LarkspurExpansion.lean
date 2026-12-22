import KalePrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ δ ξ η : ℤ} {f : ℕ → ℤ}

theorem larkspur_choose (odd : Odd P) (d j : ℕ) :
    ∃ Y : ℤ, P*Y ≡ d [ZMOD 2^j] := by
  have cop : IsCoprime P (2:ℤ) := by
    obtain ⟨a,ha⟩ := odd
    exact ⟨1,-a,by rw [ha];ring⟩
  obtain ⟨x,y,eq⟩ := cop.pow_right (n:=j)
  refine ⟨x*d,Int.modEq_iff_dvd.mpr ⟨y*d,?_⟩⟩
  linear_combination -(d:ℤ)*eq

theorem larkspur_expand (odd : Odd Q) (op : Odd P) (w n : ℕ)
    (eq : P*q=(Q:ℤ)+α*2^w+β*(2^w)^2)
    (main : (q:ℤ)*d ≡ 1+δ*(2^w)^2*(d:ℤ)^2 [ZMOD ((2:ℤ)^w)^(n+1)]) :
    (Q:ℤ)^(n+1)*d ≡ P*ulmusH Q (2^w) n (ulmusCoeff α (β*Q) (P^2*δ))
      [ZMOD ((2:ℤ)^w)^(n+1)] := by
  obtain ⟨Y,hit⟩ := larkspur_choose op d (w*(n+1))
  rw [pow_mul] at hit
  have quad : ((Q:ℤ)+α*2^w+β*(2^w)^2)*Y ≡
      1+P^2*δ*(2^w)^2*Y^2 [ZMOD ((2:ℤ)^w)^(n+1)] := by
    rw [←eq,mul_comm P (q:ℤ),mul_assoc,show P^2*δ*(2^w)^2*Y^2=δ*(2^w)^2*(P*Y)^2 by ring]
    exact (hit.mul_left q).trans (main.trans ((((hit.symm.pow 2).mul_left (δ*(2^w)^2)).add_left 1)))
  have step := (ulmus_expand odd w n quad).mul_left P
  rw [mul_left_comm] at step
  exact (hit.symm.mul_left _).trans step

#print axioms larkspur_choose
#print axioms larkspur_expand

end FiveSeedForest
