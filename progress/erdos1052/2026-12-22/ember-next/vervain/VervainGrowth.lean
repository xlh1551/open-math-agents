import VervainDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_growth (high : 5≤r) : 4*(r+1)≤2^r := by
  induction r,high using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ];omega

theorem vervain_scale (kp : 2≤k) (high : 56*k≤t) (eq : b=t/(8*k)+1) :
    8≤b ∧ t<8*k*b ∧ t/4+(8+b*4)*k≤t := by
  have q := Nat.div_mul_le_self t (8*k)
  have step := Nat.lt_mul_div_succ t (show 0<8*k by omega)
  have ge := (Nat.le_div_iff_mul_le (show 0<8*k by omega)).mpr
    (show 7*(8*k)≤t by omega)
  rw [←eq] at step
  have bound : 2*((8+b*4)*k)=24*k+t/(8*k)*(8*k) := by rw [eq];ring
  omega

theorem vervain_cutoff (kp : 2≤k) (high : 56*k≤t) (eq : b=t/(8*k)+1) (low : 2^t≤N) :
    t*(256*(2^b)^4)^k≤N := by
  have exp := (vervain_scale kp high eq).2.2
  have bound : t≤2^(t/4) := by have := vervain_growth (show 5≤t/4 by omega);omega
  apply (Nat.mul_le_mul_right _ bound).trans
  rw [show (256:ℕ)=2^8 by decide,←pow_mul,←pow_add,←pow_mul,←pow_add]
  exact (Nat.pow_le_pow_right (by decide) exp).trans low

#print axioms vervain_growth
#print axioms vervain_scale
#print axioms vervain_cutoff

end FiveSeedForest
