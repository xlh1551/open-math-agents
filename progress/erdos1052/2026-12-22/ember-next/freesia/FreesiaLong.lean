import FreesiaClip

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem freesia_long (H : FreesiaData d j v q r) (big : 29≤v) : False := by
  have first : 2^(2*v+1) ≡ 0 [MOD 2^31] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
  have aux : (2:ℤ)^(v+2) ≡ 0 [ZMOD ((2:ℕ)^31:ℤ)] := by
    have := Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr
      (pow_dvd_pow 2 (by omega : 31≤v+2)))
    push_cast at this ⊢
    exact this
  have id : (q:ℤ)+2^(v+2)*r=1+2*r^2+2^(2*v+1) := by
    rw [H.val,pow_add (2:ℤ) v 2,pow_succ (2:ℤ) (2*v),mul_comm 2 v,pow_mul]
    ring
  have hit : q ≡ 1+2*r.natAbs^2 [MOD 2^31] := by
    apply Int.natCast_modEq_iff.mp
    have a := (aux.mul_right r).add_left (q:ℤ)
    have b := (Int.natCast_modEq_iff.mpr first).add_left (1+2*r^2)
    rw [id,zero_mul,add_zero] at a
    push_cast at b ⊢
    rw [sq_abs]
    rw [add_zero] at b
    exact a.symm.trans b
  have jbig := H.room
  have use := (H.main.of_dvd (pow_dvd_pow 2 (by omega : 31≤j))).trans (hit.mul_left d)
  have van := (first.mul_right (d^2)).add_right 1
  rw [zero_mul,zero_add] at van
  have main := van.symm.trans use
  have nz := freesia_nonzero H
  have sm := abs_le.mp H.sm
  let i : Fin 180 := ⟨r.natAbs-1,by omega⟩
  have ok := freesia_limit i
  rw [show i.val+1=r.natAbs by change r.natAbs-1+1=r.natAbs;omega] at ok
  exact freesia_clip main ok H.legal (by have := H.odd;omega)

#print axioms freesia_long

end FiveSeedForest
