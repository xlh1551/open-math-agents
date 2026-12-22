import SpireaModulo

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spirea_cubic (cop : (X^3).Coprime (1+a*X)) (eq : Y+a=(a^2+C)*X)
    (md : d*(1+a*X) ≡ 1+C*X^2*d^2 [MOD X^3]) :
    d ≡ 1+X*Y [MOD X^3] := by
  have lo := md.of_dvd (pow_dvd_pow X (show 1≤3 by decide))
  rw [pow_one] at lo
  have one : 1+a*X ≡ 1 [MOD X] := Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  have two : 1+C*X^2*d^2 ≡ 1 [MOD X] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) C) _)
  have low : d ≡ 1 [MOD X] := by
    simpa only [mul_one] using ((one.mul_left d).symm.trans (lo.trans two))
  have up := (((low.pow 2).mul_left C).mul_left' (X^2)).add_left 1
  rw [one_pow,mul_one,←pow_succ,mul_left_comm _ C,←mul_assoc C,mul_comm (X^2) C] at up
  have id : (1+X*Y)*(1+a*X) = 1+C*X^2+X^3*((a^2+C)*a) := by
    nlinarith only [congrArg (fun z => z*(X+X^2*a)) eq]
  apply Nat.ModEq.cancel_right_of_coprime cop
  rw [id]
  exact (md.trans up).trans (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).symm

#print axioms spirea_cubic

end FiveSeedForest
