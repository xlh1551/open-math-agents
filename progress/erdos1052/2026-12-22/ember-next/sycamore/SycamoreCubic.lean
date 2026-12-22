import SycamoreStep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sycamore_cubic (dv : X∣T) (sq : Y∣X^2)
    (val : A*q=T+1) (eq : R+A*T=A*(1+T^2+A^2*Y)) :
    R*q ≡ A^2*Y+1 [MOD X*Y] := by
  have cube : X*Y∣T^3 := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul dv (sq.trans (pow_dvd_pow_of_dvd dv _))
  have tail : X*Y∣T*A^2*Y := Nat.mul_dvd_mul (dvd_mul_of_dvd_left dv _) dvd_rfl
  have id : R*q=A^2*Y+1+(T^3+T*A^2*Y) := by
    have mul := congrArg (· * q) eq
    rw [add_mul,mul_right_comm A T,mul_right_comm A (1+T^2+A^2*Y),val] at mul
    nlinarith only [mul]
  rw [id]
  exact Nat.add_modEq_left_iff.mpr (dvd_add cube tail)

#print axioms sycamore_cubic

end FiveSeedForest
