import TulipAlign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_q (H : Sweetpea e d j h u g m q)
    (cut : 4*l+1≤u) (az : A=1+2^l*z) (db : d=A+(2^l)^3*B) :
    q ≡ 1 [MOD 2^l] := by
  have dm : d ≡ 1 [MOD 2^l] := by
    rw [db,az,add_assoc,add_comm 1]
    apply Nat.add_modEq_right_iff.mpr
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  have eq := dm.symm.mul_right q
  rw [one_mul,←H.lower.first] at eq
  exact eq.trans (Nat.add_modEq_right_iff.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _))

theorem tulip_shift (even : 2∣B) (xe : 2∣x) (oz : Odd z) (md : q ≡ 1 [MOD x])
    (dv : 2*x∣B*q+t+z^3+x*z*t) :
    Odd t ∧ B+(t+z^3) ≡ x [MOD 2*x] := by
  have ev := (dvd_mul_right 2 x).trans dv
  have ev1 := dvd_mul_of_dvd_left even q
  have ev2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xe z) t
  have oz3 := Nat.odd_iff.mp (show Odd (z^3) from oz.pow)
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have bm : B*q ≡ B [MOD 2*x] := by
    obtain ⟨k,hk⟩ := even
    have mul := (md.mul_left' 2).mul_left k
    rw [mul_one,←mul_assoc,mul_comm k 2,←hk] at mul
    exact mul
  have zm : z*t ≡ 1 [MOD 2] := Nat.odd_iff.mp (oz.mul ot)
  have xm := zm.mul_left' x
  rw [mul_one,←mul_assoc,mul_comm x 2] at xm
  have key := (((bm.add_right t).add_right (z^3)).add xm).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)
  rw [add_assoc B t] at key
  refine ⟨ot,Nat.ModEq.add_right_cancel' x (key.trans ?_)⟩
  rw [←two_mul]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm

#print axioms tulip_q
#print axioms tulip_shift

end FiveSeedForest
