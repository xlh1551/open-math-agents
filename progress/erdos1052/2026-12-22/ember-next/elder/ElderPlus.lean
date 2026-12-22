import ElderHit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_cpow (P : ElderShape u j x y b S R B C) : C=2^(2+x+u) := by
  rw [P.scale,P.base,P.value,pow_add,pow_add];rfl

theorem elder_plus (H : ElderData e d j u t q)
    (P : ElderShape u j x y b S R B C) (eq : q=B+(1+2*b*R)^2) : False := by
  have form : q=B+1+4*b*(b*R^2+R) := by rw [eq];ring
  have hit : d ≡ 1+4*b*(b*R^2+R) [MOD 2^(2+x+u)] := by
    apply elder_hit (Z := 0) (M := 1) H P form (by simp) _ (by rw [mul_one,elder_cpow P])
      (by have := P.wide;omega) (by omega)
    exact Nat.modEq_one
  have pp := P.orr
  have cap := P.cap
  have bp : 0<b := by rw [P.base];positivity
  have dv := Nat.le_of_dvd (show 0<4*b^2 by positivity) P.div
  rw [P.full] at dv
  have s : S≤2*b := by
    apply Nat.le_of_mul_le_mul_left _ bp
    nlinarith only [dv]
  have F : 1+4*b*R≤2*b^2 := by
    have br : 2*R+1≤b := by nlinarith only [s,cap,show 1≤R by omega]
    nlinarith only [Nat.mul_le_mul_left b br,bp]
  let m := 1+x*2
  have pm : 2^m=2*b^2 := by unfold m;rw [pow_add,pow_mul,P.base];rfl
  have div : 2^(m+3)∣2^(2+x+u) := by
    rw [←elder_cpow P,P.scale,P.full,pow_add,pm]
    obtain ⟨v,hv⟩ := (elder_small_R P).2.2.1
    exact ⟨v,by rw [hv];ring⟩
  have rs : R^2 ≡ 1 [MOD 4] := by
    obtain ⟨w,rfl⟩ := Nat.odd_iff.mpr pp
    rw [show (2*w+1)^2=4*(w^2+w)+1 by ring]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  have isolated : d ≡ (1+4*b*R)+2*2^m [MOD 2^(m+3)] := by
    apply (hit.of_dvd div).trans
    have aux := (rs.mul_left' (4*b^2)).add_left (1+4*b*R)
    rw [pow_add,pm,show 2*b^2*2^3=4*b^2*4 by ring]
    convert aux using 1 <;> ring
  have := iris_block H.legal (by have := H.odd;omega) (by positivity) isolated
  omega

#print axioms elder_cpow
#print axioms elder_plus

end FiveSeedForest
