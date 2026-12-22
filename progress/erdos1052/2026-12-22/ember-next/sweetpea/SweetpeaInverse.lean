import SweetpeaSeparator

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sweetpea_inverse (main : Y*d^2+1 ≡ d*q [MOD Y*2])
    (xy : X∣Y) (sq : Y*2∣X^2) (dv : X∣d+A) (odd : Odd (A*d^2)) :
    d+A*(2+A*q) ≡ Y [MOD Y*2] := by
  have lo := main.of_dvd (dvd_mul_of_dvd_left xy 2)
  have one : d*q ≡ 1 [MOD X] := lo.symm.trans
    (Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left xy _))
  have zero : d*q+A*q ≡ 0 [MOD X] := by
    rw [←add_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv _)
  have vd := Nat.modEq_zero_iff_dvd.mp (((one.symm).add_right _).trans zero)
  have both : (d+A)*(1+A*q) ≡ 0 [MOD Y*2] := Nat.modEq_zero_iff_dvd.mpr
    (sq.trans (by rw [pow_two];exact Nat.mul_dvd_mul dv vd))
  have lift := ((show A*d^2 ≡ 1 [MOD 2] from Nat.odd_iff.mp odd).mul_left' Y)
  rw [mul_one] at lift
  apply Nat.ModEq.add_right_cancel' Y
  rw [←two_mul Y,mul_comm 2 Y]
  apply Nat.ModEq.trans _ (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (Y*2))).symm
  apply Nat.ModEq.trans _ both
  apply ((lift.symm.add_left _).trans _)
  rw [show d+A*(2+A*q)+Y*(A*d^2)=d+A+A*(A*q)+A*(Y*d^2+1) by ring]
  apply (main.mul_left A |>.add_left _).trans
  ring_nf
  exact Nat.ModEq.refl _

#print axioms sweetpea_inverse

end FiveSeedForest
