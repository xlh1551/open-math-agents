import MyrtleLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem myrtle_even (eg : 2∣g) (at' : A∣T) (ac : A∣C) (ax : 2*A∣X) :
    g*T*q+X*r*T+2*C*p ≡ g*T*(1+B)+2*C*r*T^2+p*X [MOD 2*A] := by
  have d1 : 2*A∣g*T := mul_dvd_mul eg at'
  have d2 : 2*A∣2*C := Nat.mul_dvd_mul_left 2 ac
  have l : 2*A∣g*T*q+X*r*T+2*C*p :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left d1 _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ax _) _)) (dvd_mul_of_dvd_left d2 _)
  have h : 2*A∣g*T*(1+B)+2*C*r*T^2+p*X :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left d1 _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d2 _) _)) (dvd_mul_of_dvd_right ax _)
  exact (Nat.modEq_zero_iff_dvd.mpr l).trans (Nat.modEq_zero_iff_dvd.mpr h).symm

theorem myrtle_lower (ot : 4∣T) (ox : 4∣X) (op : Odd p) :
    g*T*q+X*r*T+2*1*p ≠ g*T*(1+B)+2*1*r*T^2+p*X := by
  have h := Nat.odd_iff.mp op
  have a : 4∣g*T*q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ot _) _
  have b : 4∣X*r*T := dvd_mul_of_dvd_right ot _
  have c : 4∣g*T*(1+B) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ot _) _
  have d : 4∣2*1*r*T^2 := dvd_mul_of_dvd_right (dvd_trans ot (dvd_pow_self T (by decide))) _
  have f : 4∣p*X := dvd_mul_of_dvd_right ox _
  omega

#print axioms myrtle_even
#print axioms myrtle_lower

end FiveSeedForest
