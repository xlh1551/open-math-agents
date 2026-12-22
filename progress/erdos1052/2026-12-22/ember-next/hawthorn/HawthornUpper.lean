import HawthornMiddle

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem haw_top (time : 2*t=u+1) (lg : 8≤a)
    (left : 31*2^a≤32*R.natAbs) (right : 32*R.natAbs≤33*2^a)
    (eq : (q:ℤ)=2^u+(1-2^t*R)^2) :
    3*2^(2*(t+a))+4≤4*q ∧ 8*q≤9*2^(2*(t+a)) := by
  obtain ⟨T,sq,adj⟩ := eust_square eq
  have L := Nat.mul_le_mul_left (2^t) left
  have U := Nat.mul_le_mul_left (2^t) right
  rw [mul_left_comm,mul_left_comm _ 32,←pow_add] at L
  rw [mul_left_comm,mul_left_comm _ 33,←pow_add] at U
  have big : 256≤2^(t+a) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8≤t+a)
  obtain ⟨low,high⟩ := haw_square big (T:=T) (by omega) (by omega)
  have bd := Nat.pow_le_pow_right (by decide : 0<2) (by omega : u+7≤2*(t+a))
  rw [pow_add _ u] at bd
  rw [mul_comm 2 (t+a),pow_mul] at bd ⊢
  constructor <;> omega

theorem haw_upper (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (lg : 8≤a) (left : 31*2^a≤32*R.natAbs) (right : 32*R.natAbs≤33*2^a) :
    (q:ℤ)≠2^(2*bayWidth d-e)+(1-2^t*R)^2 := by
  intro eq
  have ev : bayWidth d%2≠0 := fun he => eust_even H he eq
  obtain ⟨lo,hi⟩ := haw_top H.time lg left right eq
  have sc := H.scale
  exact haw_middle (fox_band bad upper H).1 H.top H.bot (by omega) (by omega) lo hi

#print axioms haw_top
#print axioms haw_upper

end FiveSeedForest
