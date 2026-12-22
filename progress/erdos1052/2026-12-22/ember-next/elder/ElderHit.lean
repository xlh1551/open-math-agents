import ElderShape

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_hit {Z : ℕ} (H : ElderData e d j u t q)
    (P : ElderShape u j x y b S R B C) (eq : q=B+1+4*b*U)
    (val : E=1+4*b*U+C*Z) (lift : Z*E ≡ U+B*Z [MOD M])
    (pw : C*M=2^m) (le : m≤j) (mp : 0<m) : d ≡ E [MOD 2^m] := by
  have od := H.odd
  have ev := dvd_pow_self 2 (show u≠0 from H.positive.ne')
  have eb : 2∣B := by rw [P.value];exact ev
  have ec : 2∣C := by rw [P.scale];exact dvd_mul_of_dvd_right eb _
  have eo : E%2=1 := by
    have := dvd_mul_of_dvd_left ec Z
    rw [val,mul_assoc (4:ℕ)];omega
  have qo : q%2=1 := by rw [eq,mul_assoc (4:ℕ)];omega
  apply elder_unique H.main _ le mp (by omega) eo qo
  rw [←P.value,←pw]
  have hit := lift.mul_left' C
  have identity : E^2+B+C*(U+B*Z)=E*q+C*(Z*E) := by
    rw [eq,val,P.scale]
    ring
  apply Nat.ModEq.add_right_cancel' (C*(U+B*Z))
  rw [identity]
  exact hit.add_left _

theorem elder_small_R (P : ElderShape u j x y b S R B C) :
    R<b ∧ 2∣b ∧ 4∣S ∧ 4*b*(b*R^2)<C := by
  have cap := P.cap
  have odd := P.orr
  have low : 1≤R := by omega
  have gt : 4<S := by nlinarith
  have yd : 2≤y := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : y≤2)
    rw [P.side] at gt
    omega
  have dv := Nat.le_of_dvd (show 0<4*b^2 by rw [P.base];positivity) P.div
  rw [P.full] at dv
  have bp : 0<b := by rw [P.base];positivity
  have s : S≤2*b := by
    apply Nat.le_of_mul_le_mul_left _ bp
    nlinarith only [dv]
  have xp : x≠0 := by intro z;rw [P.base,z] at s;omega
  refine ⟨by nlinarith,by rw [P.base];exact dvd_pow_self _ xp,
    by rw [P.side];exact pow_dvd_pow 2 yd,?_⟩
  rw [P.scale,P.full]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega : R^2<S) bp)
    (by positivity)

#print axioms elder_hit
#print axioms elder_small_R

end FiveSeedForest
