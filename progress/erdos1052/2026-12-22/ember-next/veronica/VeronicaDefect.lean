import VeronicaGrade

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem veronica_defect (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k) :
    let E := (2:ℤ)^u-e*k
    2^m≤9*E.natAbs ∧ E.natAbs<2^(m+1) := by
  have gp := (queenflower_sweet bad H).gap
  have scale := H.scale
  have low := H.lower
  have hi := H.upper
  have far := H.far
  have vp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤(u+3)/2)
  have vm := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (u+3)/2≤m)
  have mp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8≤m)
  have mq : 2^m<4*q := by
    have := Nat.mul_lt_mul_of_pos_left low (show 0<2^2 by decide)
    rw [←pow_add,show 2+(m-2)=m by omega] at this
    exact this
  dsimp only
  rw [show (2:ℤ)^u=((2^u:ℕ):ℤ) by norm_cast,
    show (e:ℤ)*k=((e*k:ℕ):ℤ) by norm_cast,pow_succ]
  rcases H.witness.eq with ⟨_,eq⟩|⟨neg,eq⟩
  · omega
  rcases veronica_grade bad H neg with edge|large
  · have bound := veronica_edge bad H edge
    rw [show (u+3)/2=m by omega] at eq
    omega
  have gap := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (u+3)/2+3≤m)
  rw [pow_add] at gap
  omega

#print axioms veronica_defect

end FiveSeedForest
