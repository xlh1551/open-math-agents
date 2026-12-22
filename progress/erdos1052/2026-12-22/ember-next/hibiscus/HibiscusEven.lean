import HibiscusFifth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_even (dv : f∣x^k+2^v) (eq : f=2^a+x) (pos : 0<x)
    (cap : x<2^t) (kp : 0<k) (small : v<a) : a≤k*t := by
  by_contra! no
  have upper := Nat.pow_lt_pow_left cap kp.ne'
  rw [←pow_mul,mul_comm t] at upper
  have low := Nat.le_of_dvd (by positivity) dv
  have first := Nat.pow_le_pow_right (by decide : 0<2) (show k*t≤a-1 by omega)
  have second := Nat.pow_le_pow_right (by decide : 0<2) (show v≤a-1 by omega)
  have : 2^(a-1)*2=(2:ℕ)^a := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  omega

theorem hibiscus_fourth (H : NettleUpper e d f a j h q) (eq : f=2^a+x)
    (pos : 0<x) (cap : x<2^t) (lo : 3*a<e) (hi : e<4*a) : a≤4*t := by
  have dv := nettle_fourth H eq le_rfl hi.le
  rw [Nat.sub_self,pow_zero,one_mul] at dv
  exact hibiscus_even dv eq pos cap (by decide) (by omega)

theorem hibiscus_sixth (H : NettleUpper e d f a j h q) (eq : f=2^a+x)
    (pos : 0<x) (cap : x<2^t) (lo : 5*a<e) (hi : e<6*a) : a≤6*t := by
  have dv := dvd_mul_of_dvd_right (nettle_fourth H eq (by omega : 4*a≤e) le_rfl) (2^(6*a-e))
  rw [Nat.sub_self,pow_zero,mul_add,mul_one,←mul_assoc,←pow_add,
    show 6*a-e+(e-4*a)=a*2 by omega,pow_mul] at dv
  have z : f ≡ 0 [MOD f] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl f)
  have sq : x^2 ≡ (2^a)^2 [MOD f] := by
    have ident : x^2+2*2^a*f=(2^a)^2+f*f := by rw [eq];ring
    have rel := (Nat.ModEq.refl (a:=x^2)).add (z.mul_left (2*2^a))
    rw [ident] at rel
    simpa using rel.symm.trans ((Nat.ModEq.refl (a:=(2^a)^2)).add (z.mul_left f))
  have dd : f∣x^6+2^(6*a-e) := by
    rw [show (6:ℕ)=2+4 by decide,pow_add x]
    exact Nat.modEq_zero_iff_dvd.mp (((sq.mul_right (x^4)).add_right _).trans
      (Nat.modEq_zero_iff_dvd.mpr dv))
  exact hibiscus_even dd eq pos cap (by decide) (by omega)

#print axioms hibiscus_even
#print axioms hibiscus_fourth
#print axioms hibiscus_sixth

end FiveSeedForest
