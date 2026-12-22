import ReedSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem reed_small (mp : 0<M) (bm : B≤M) (qm : q≤M) (ra : R≤a) :
    (4*B+q^2)*a+3*q^2*R≤8*M^2*a := by
  have low := bm.trans (show M≤M^2 by rw [pow_two];exact Nat.le_mul_of_pos_right _ mp)
  have high := Nat.pow_le_pow_left qm 2
  have l := Nat.mul_le_mul_right a (show 4*B+q^2≤5*M^2 by omega)
  have r := Nat.mul_le_mul (Nat.mul_le_mul_left 3 high) ra
  rw [mul_assoc 5] at l
  rw [mul_assoc 3 (M^2)] at r
  rw [mul_assoc 8]
  omega

theorem reed_strict (bp : 0<B) (qr : 7*q≤R) (ra : R<a) :
    2*B*R+7*B*q<(4*B+q^2)*a+3*q^2*R := by
  have h := Nat.mul_le_mul_left B qr
  have g := Nat.mul_lt_mul_of_pos_left ra bp
  rw [mul_left_comm B] at h
  rw [add_mul,mul_assoc 4,mul_assoc 7,mul_assoc 2]
  omega

theorem reed_limit (tp : 0<T) (qm : q≤M) (a2 : a^2≤q*R*T)
    (room : 64*M^5*R<T) : 8*M^2*a<T := by
  have h := Nat.mul_le_mul_right T (Nat.mul_le_mul_right R qm)
  have high : (8*M^2*a)^2<T^2 := by
    calc
      _ = 64*M^4*a^2 := by ring
      _ ≤ 64*M^4*(M*R*T) := Nat.mul_le_mul_left _ (a2.trans h)
      _ = 64*M^5*R*T := by ring
      _ < _ := by rw [pow_two];exact Nat.mul_lt_mul_of_pos_right room tp
  by_contra! no
  exact high.not_ge (Nat.pow_le_pow_left no 2)

#print axioms reed_small
#print axioms reed_strict
#print axioms reed_limit

end FiveSeedForest
