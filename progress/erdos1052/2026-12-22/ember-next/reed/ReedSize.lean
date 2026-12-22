import ReedReduce

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem reed_large (qp : 0<q) (rp : 0<R) (tp : 0<T)
    (sq : R^2=B*T) (room : 64*R<T) (eq : Y^2+B=q*Y+q*(R*T^3)) :
    3*R*T<Y := by
  have first : R*T^3≤Y^2+B := by
    rw [eq]
    exact (Nat.le_mul_of_pos_left _ qp).trans (Nat.le_add_left _ _)
  have b : B≤R^2*T^2 := by
    rw [sq]
    exact (Nat.le_mul_of_pos_right B tp).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have strict : 10*R^2*T^2<R*T^3 := by
    have h := Nat.mul_lt_mul_of_pos_right (show 10*R<T by omega)
      (by positivity : 0<R*T^2)
    rw [show 10*R^2*T^2=10*R*(R*T^2) by ring,show R*T^3=T*(R*T^2) by ring]
    exact h
  by_contra! no
  have small := Nat.pow_le_pow_left no 2
  rw [show (3*R*T)^2=9*(R^2*T^2) by ring] at small
  rw [mul_assoc 10] at strict
  omega

theorem reed_lower (tp : 0<T) (large : 3*R*T<Y)
    (link : Y=R+(T+1)*a) : R<a := by
  by_contra! no
  have h := Nat.mul_le_mul_left (T+1) no
  have g := Nat.le_mul_of_pos_right R tp
  rw [add_mul T 1 R,one_mul,mul_comm T R] at h
  rw [mul_assoc] at large
  omega

theorem reed_upper (qr : q≤R) (tp : 0<T)
    (eq : (T+1)*a^2+2*R*a+B+q*R*T=q*a+q*R*(T^2+1)) : a^2≤q*R*T := by
  have le := Nat.mul_le_mul_right a qr
  have step : (T+1)*a^2≤q*R*(T^2+1) := by
    rw [mul_assoc 2] at eq
    omega
  have cmp : T^2+1≤(T+1)*T := by rw [pow_two,add_mul,one_mul];omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<T+1 by omega)
  apply step.trans
  rw [mul_left_comm (T+1)]
  exact Nat.mul_le_mul_left _ cmp

#print axioms reed_large
#print axioms reed_lower
#print axioms reed_upper

end FiveSeedForest
