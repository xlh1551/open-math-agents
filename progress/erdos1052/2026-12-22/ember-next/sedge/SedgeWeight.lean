import SedgeCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_weight (bp : 0<B) (bm : B≤M)
    (sq : R^2=B*T) (hb : b≤1)
    (lo : T^(2*n+1)≤X^4) (hi : X^4≤25*M^3*T^(2*n+1))
    (lt : R≤Y) (gt : Y≤3*R) (scale : 4*k=2*n+4+2*b) :
    T^(4*k-1)≤(Y*X*R^b)^4 ∧ (Y*X*R^b)^4≤2025*M^7*T^(4*k-1) := by
  obtain ⟨rad,lim⟩ := sedge_four bp bm sq
  have l := rad.trans (Nat.pow_le_pow_left lt 4)
  have r : Y^4≤81*(M^2*T^2) := by
    apply (Nat.pow_le_pow_left gt 4).trans
    rw [mul_pow];exact Nat.mul_le_mul_left _ lim
  have pos : 0<M := by omega
  have u : M^(5+2*b)≤M^7 := Nat.pow_le_pow_right pos (by omega)
  have eq : 4*k-1=2*n+3+2*b := by omega
  rw [mul_pow,mul_pow,show (R^b)^4=(R^4)^b by rw [←pow_mul,←pow_mul,mul_comm b],eq]
  constructor
  · calc
      _ = T^2*T^(2*n+1)*(T^2)^b := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul l lo) (Nat.pow_le_pow_left rad b)
  calc
    _ ≤ 81*(M^2*T^2)*(25*M^3*T^(2*n+1))*(M^2*T^2)^b :=
      Nat.mul_le_mul (Nat.mul_le_mul r hi) (Nat.pow_le_pow_left lim b)
    _ = 2025*M^(5+2*b)*T^(2*n+3+2*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)

theorem sedge_slack (mp : 0<M) (mh : 1024*M^4≤H) :
    16≤H ∧ M^2≤H ∧ 550*M^4+1≤H ∧ 2025*M^7≤H^2 := by
  have pos : 0<M^4 := by positivity
  have le := Nat.pow_le_pow_right mp (by decide : 2≤4)
  refine ⟨by omega,by omega,by omega,?_⟩
  apply le_trans _ (Nat.pow_le_pow_left mh 2)
  rw [mul_pow,←pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right mp (by decide))

#print axioms sedge_weight
#print axioms sedge_slack

end FiveSeedForest
