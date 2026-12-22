import WintergreenCredit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_product (legal : Ivy (R-1)) (odd : R%2=1) (ok : Ivy y) :
    4*xyrisBits (R*y)≤(xyrisBits R+3)*xyrisBits y := by
  induction ok with
  | zero => simp [xyris_zero]
  | @even y _ ih =>
    rw [mul_left_comm,xyris_even,xyris_even]
    exact ih
  | @ones y _ ih =>
    rw [winter_four,show R*(16*y+15)=2^4*(R*y)+15*R by ring]
    have s := xyris_add (2^4*(R*y)) (15*R)
    rw [xyris_pow] at s
    have := winter_label legal odd
    rw [mul_add (xyrisBits R+3)]
    omega

theorem winter_weight_sum (low : x<2^k) (high : 2^k∣y) :
    xyrisBits (y+x)=xyrisBits y+xyrisBits x := by
  obtain ⟨z,rfl⟩ := high
  rw [aralia_join _ low,xyris_pow]

theorem winter_gap (low : x<2^k) (high : 2^k∣y) (both : 2^k∣T) (le : y<T) :
    y+x<T := by
  have mul := Nat.dvd_sub both high
  have more := Nat.le_of_dvd (by omega : 0<T-y) mul
  omega

#print axioms winter_product
#print axioms winter_weight_sum
#print axioms winter_gap

end FiveSeedForest
