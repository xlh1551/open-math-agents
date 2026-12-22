import BellflowerResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bell_large (rp : 0 < R) (small : 18*R ≤ Y)
    (left : Y ≤ T+R) (right : T ≤ Y+R) :
    3*(2*Y^2)+4 ≤ 4*(1+2*T^2) ∧ 8*(1+2*T^2) ≤ 9*(2*Y^2) := by
  have lo := Nat.pow_le_pow_left (show 17*Y ≤ 18*T by omega) 2
  have hi := Nat.pow_le_pow_left (show 18*T ≤ 19*Y by omega) 2
  have big := Nat.pow_le_pow_left (show 18 ≤ Y by omega) 2
  rw [mul_pow,mul_pow] at lo hi
  constructor <;> omega

theorem bell_small (small : Y < 18*R) (right : T ≤ Y+R)
    (le : q ≤ 1+2*T^2) :
    2*Y^2 < 648*R^2 ∧ q < 723*R^2 := by
  have lo := Nat.pow_lt_pow_left small (by decide : (2:ℕ)≠0)
  have hi := Nat.pow_lt_pow_left (show T < 19*R by omega) (by decide : (2:ℕ)≠0)
  rw [mul_pow] at lo hi
  omega

theorem bell_fourth (sc : 2*m=u+g) (low : 2^m<4*q) (upper : q < 723*R^2) :
    2^(u+g)<2^23*R^4 := by
  have cmp := Nat.pow_lt_pow_left (by omega : 2^m < (4*723)*R^2) (by decide : (2:ℕ)≠0)
  rw [←pow_mul,mul_comm m 2,sc,mul_pow,←pow_mul R] at cmp
  exact cmp.trans_le (Nat.mul_le_mul_right (R^4) (by decide))

#print axioms bell_large
#print axioms bell_small
#print axioms bell_fourth

end FiveSeedForest
