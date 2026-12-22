import YellowwoodSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_power (count : 33^t*L ≤ 2^b*40^t)
    (frac : 40^r ≤ 33^r*2^c) : L^r ≤ 2^(b*r+c*t) := by
  have p := Nat.pow_le_pow_left count r
  have q := Nat.pow_le_pow_left frac t
  rw [mul_pow,mul_pow,←pow_mul (2:ℕ),←pow_mul (40:ℕ),←pow_mul (33:ℕ)] at p
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm r t] at q
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 33^(t*r))
  apply p.trans
  rw [pow_add,mul_left_comm (33^(t*r))]
  exact Nat.mul_le_mul_left _ q

theorem yellow_early_power
    (count : 33^(yellowCut w y+w)*L≤2^30*40^(yellowCut w y+w)) :
    L^162≤2^(9338+155*w+45*y) := by
  apply (yellow_power (r:=162) (c:=45) count (by decide +kernel)).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold yellowCut yellowK
  omega

theorem yellow_late_power (y : ℕ)
    (count : 33^(w+(w-yellowK (2*w)))*L≤2^(57+yellowK (2*w))*40^(w+(w-yellowK (2*w)))) :
    L^162≤2^(9338+155*w+45*y) := by
  apply (yellow_power (r:=162) (c:=45) count (by decide +kernel)).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold yellowK
  omega

theorem yellow_sum (first : x^162≤2^(9338+155*w+45*y)) (second : z^162≤2^(9338+155*w+45*y)) :
    (x+z)^162≤2^(9500+155*w+45*y) := by
  have bd : (max x z)^162≤2^(9338+155*w+45*y) := by
    rcases le_total x z with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  apply (Nat.pow_le_pow_left (by omega : x+z≤2*max x z) 162).trans
  rw [mul_pow,show 9500+155*w+45*y=162+(9338+155*w+45*y) by omega,pow_add 2 162]
  exact Nat.mul_le_mul_left _ bd

#print axioms yellow_power
#print axioms yellow_early_power
#print axioms yellow_late_power
#print axioms yellow_sum

end FiveSeedForest
