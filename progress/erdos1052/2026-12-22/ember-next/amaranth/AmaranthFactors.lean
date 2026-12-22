import AmaranthMaximum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem amaranth_factors (h : ℕ) (wide : 2*A ≤ 5*w) :
    ((w+1)*(A+1))^h ≤ (3^h*2^((2*h+4)*(2*h)))*2^w := by
  have cap : (w+1)*(A+1) ≤ 3*(w+1)^2 := by
    calc
      _ ≤ (w+1)*(3*(w+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  apply (Nat.pow_le_pow_left cap h).trans
  rw [mul_pow,←pow_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ (amaranth_poly (2*h) w)

theorem amaranth_combine (count : L^h ≤ (2^52*((w+1)*(A+1)*T))^h*2^(c*(w+A+4)))
    (wide : 2*A ≤ 5*w) (size : T^h ≤ C*2^(w+2*A+2)) :
    L^h ≤ (2^(52*h)*(3^h*2^((2*h+4)*(2*h)))*C)*2^(w+(w+2*A+2)+c*(w+A+4)) := by
  apply count.trans
  rw [mul_pow,mul_pow ((w+1)*(A+1)),←pow_mul (2:ℕ)]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (amaranth_factors h wide) size))).trans
  rw [pow_add (2:ℕ) (w+(w+2*A+2)),pow_add (2:ℕ) w (w+2*A+2)]
  exact le_of_eq (by ring)

#print axioms amaranth_factors
#print axioms amaranth_combine

end FiveSeedForest
