import TulipScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_base (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (S : TulipScale u g m p n v l a b c r)
    (size : A≤2^p) (large : 1<A) (short : 2*p<3*l) (dv : 2^l∣A-1) :
    ∃ R t, A*R=(A-1)^3+1 ∧ q=R+2^(3*l)*t ∧ 0<t ∧ t<2^c := by
  have ns := S.ns
  have cut := S.cut
  have ms := S.ms
  have deep := S.deep
  have gp := H.gap
  obtain ⟨R,bd,eq,_⟩ := thistle_inverse large size
    (show 2*p<2*p+1 by omega) (by omega) dv
  have lift : A*R ≡ 1 [MOD 2^(3*l)] := by
    rw [eq]
    apply Nat.add_modEq_right_iff.mpr
    have mul := pow_dvd_pow_of_dvd dv 3
    rw [←pow_mul,mul_comm l 3] at mul
    exact mul
  have am : A ≡ d [MOD 2^(3*l)] := by
    apply (Nat.modEq_iff_dvd' (by have := T.split;omega : A≤d)).mpr
    rw [T.split,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have low : A*q ≡ 1 [MOD 2^(3*l)] := by
    apply (am.mul_right q).trans
    rw [←H.lower.first]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  have odd : Odd A := by
    have val : A%2=d%2 := am.of_dvd (dvd_pow_self 2 (by have := S.lp;omega : 3*l≠0))
    exact Nat.odd_iff.mpr (by have := H.eight;omega)
  have md := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right (3*l)).symm
    (lift.trans low.symm)
  have gl := ginger_low H.lower (m:=m) (by have := H.grade;have := H.scale;omega) (by omega)
  have lt := Nat.pow_le_pow_right (by decide : 0<2) (show 2*p+1≤m-2 by omega)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : R≤q)).mp md
  have tp : 0<t := by
    by_contra! tiny
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have upper := H.upper
  rw [ms,pow_add] at upper
  exact ⟨R,t,eq,by omega,tp,lt_of_mul_lt_mul_left (by omega : 2^(3*l)*t<2^(3*l)*2^c)
    (Nat.zero_le _)⟩

#print axioms tulip_base

end FiveSeedForest
