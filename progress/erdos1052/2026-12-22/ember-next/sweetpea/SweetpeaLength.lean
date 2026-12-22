import SweetpeaNegative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sweetpea_length
    (main : 2^u*d^2+1 ≡ d*q [MOD 2^j]) (room : u<j)
    (hi : w≤u) (dv : 2^w∣d+A)
    (qp : q+2<2^m) (size : A≤2^p)
    (bound : 2^u≤A*(2+A*q)) (scale : 2*m=u+g) :
    u<4*p+g ∧ w<3*p+g := by
  have ap : 0<A := by
    by_contra! no
    rw [show A=0 by omega,zero_mul] at bound
    have : 0<2^u := by positivity
    omega
  have one : d*q ≡ 1 [MOD 2^w] := (main.of_dvd (pow_dvd_pow 2
    (by omega : w≤j))).symm.trans
      (Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _))
  have td : 2^w∣1+A*q := Nat.modEq_zero_iff_dvd.mp (by
    apply (one.symm.add_right _).trans
    rw [←add_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv _))
  have cost : 2+A*q<2^(p+m) := by
    rw [pow_add]
    apply lt_of_le_of_lt (show 2+A*q≤A*(q+2) by rw [mul_add];omega)
    exact (Nat.mul_lt_mul_of_pos_left qp ap).trans_le (Nat.mul_le_mul_right _ size)
  have fit := (Nat.le_of_dvd (by omega : 0<1+A*q) td).trans_lt (show 1+A*q<2^(p+m) by omega)
  have pay := bound.trans_lt ((Nat.mul_lt_mul_of_pos_left cost ap).trans_le
    (Nat.mul_le_mul_right _ size))
  rw [←pow_add] at pay
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp pay
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp fit
  omega

#print axioms sweetpea_length

end FiveSeedForest
