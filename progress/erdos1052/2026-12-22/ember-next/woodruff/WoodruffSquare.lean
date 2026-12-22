import WoodruffSlack

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem woodruff_near (ep : 0<e) (le : w≤k*G) (large : 3*k^2*G≤e)
    (cap : 5*e≤6*(k*w)) : False := by
  have small := Nat.mul_le_mul_left k le
  rw [←mul_assoc,←pow_two] at small
  rw [mul_assoc 3] at large
  omega

theorem woodruff_far (kp : 0<k) (sq : u^2<2*e*G) (large : 3*k^2*G≤e)
    (cap : 5*e≤6*(k*u)) : False := by
  have lt : 25*e^2<72*(k^2*G*e) := by
    calc
      _ = (5*e)^2 := by ring
      _ ≤ (6*(k*u))^2 := Nat.pow_le_pow_left cap 2
      _ = 36*k^2*u^2 := by ring
      _ < 36*k^2*(2*e*G) := Nat.mul_lt_mul_of_pos_left sq (by positivity)
      _ = _ := by ring
  have lo := Nat.mul_le_mul_right e large
  rw [mul_assoc 3,mul_assoc 3,←pow_two] at lo
  omega

#print axioms woodruff_near
#print axioms woodruff_far

end FiveSeedForest
