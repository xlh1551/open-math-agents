import AcaciaDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem acacia_height (avoid : ¬3∣e) (big : 1<d) (dv : d∣2^e+1)
    (proper : d<2^e+1) (le : h≤c)
    (low : 2^(c-h)≤2^c-d) (high : 2^c-d<2^(c-h+2)) : 4*h<e+13 := by
  have bound := acacia_all avoid big dv proper c
  have p : 0<2^(c-h) := by positivity
  rw [show elmDistance d (2^c)=2^c-d by unfold elmDistance;omega] at bound
  have fit := bound.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left high (by decide : (4:ℕ)≠0)) (by positivity))
  rw [show (32:ℕ)=2^5 by decide,←pow_mul,←pow_add,←pow_add] at fit
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp fit
  omega

#print axioms acacia_height

end FiveSeedForest
