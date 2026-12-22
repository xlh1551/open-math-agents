import ElderPlus

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_lift {Z : ℕ} (P : ElderShape u j x y b S R B C)
    (ur : U+R=b*R^2) (zr : Z+R+3*b*R^2=B)
    (val : E=1+4*b*U+C*Z) : Z*E ≡ U+B*Z [MOD 2*B] := by
  obtain ⟨_,eb,_,_⟩ := elder_small_R P
  have ev : 2∣B := by rw [P.full];exact dvd_mul_of_dvd_left eb _
  have em : 2∣3*b*R^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right eb _) _
  have oz : Z%2=1 := by have := P.orr;omega
  have id : Z*E+4*b*R*B=U+B+4*b^2*(R^2*Z+3*R^3)+C*Z^2 := by
    rw [val]
    nlinarith only [ur,zr,congrArg (fun t : ℕ => 4*b*Z*t) ur,
      congrArg (fun t : ℕ => 4*b*R*t) zr]
  have dv : 2*B∣4*b*R*B := ⟨2*b*R,by ring⟩
  have dc : 2*B∣C := ⟨2*b,by rw [P.scale];ring⟩
  have left : Z*E ≡ U+B [MOD 2*B] := by
    apply (Nat.add_modEq_left_iff.mpr dv).symm.trans
    rw [id,add_assoc (U+B)]
    exact Nat.add_modEq_left_iff.mpr (dvd_add (dvd_mul_of_dvd_left P.div _)
      (dvd_mul_of_dvd_left dc _))
  have mod : Z ≡ 1 [MOD 2] := oz
  have hit := mod.mul_left' B
  rw [mul_one,mul_comm B 2] at hit
  exact left.trans (hit.symm.add_left _)

#print axioms elder_lift

end FiveSeedForest
