import HibiscusCubic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_cube {K L P Q δ : ℕ} (pp : 0<P) (one : K*δ+1=P*L)
    (two : δ^3=K*P*Q+L) :
    ∃W : ℕ,0<W ∧ K^3*L+1=P*W ∧
      W+3*P*L^2+K^4*Q=3*L+P^2*L^3 := by
  have cube : (K*δ)^3+3*(P*L)^2+1=(P*L)^3+3*(P*L) := by rw [←one];ring
  rw [mul_pow,two] at cube
  have eq : K^3*L+1+P*(3*P*L^2+K^4*Q)=P*(3*L+P^2*L^3) := by
    nlinarith only [cube]
  have dv : P∣K^3*L+1 := by
    apply (Nat.dvd_add_left (dvd_mul_right P (3*P*L^2+K^4*Q))).mp
    rw [eq]
    exact dvd_mul_right _ _
  obtain ⟨W,hw⟩ := dv
  refine ⟨W,?_,hw,?_⟩
  · by_contra! no
    rw [show W=0 by omega,mul_zero] at hw
    omega
  rw [hw,←mul_add] at eq
  rw [add_assoc]
  exact Nat.eq_of_mul_eq_mul_left pp eq

#print axioms hibiscus_cube

end FiveSeedForest
