import NigellaSlack

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P Q : ℕ}

theorem ng_gain (gain : MuGain e j u g k q) (up : 0<u) (split : e=2*j+u)
    (wt : P*q≤Q*2^k) (qp : 0<Q) (unit : 2^a*Q^b≤P^b) (bp : 0<b) :
    b*(2*u^2)+6*a*e<b*((3*e+u)*g)+(30*a+12*(b-1))*u := by
  have cost := gain (.inl wt) qp (ng_fraction unit bp (j/u-1))
  have floor := ng_floor up split
  have div := Nat.lt_mul_div_succ (a*(j/u-1)) bp
  have rounded : a*(j/u-1)≤b*(a*(j/u-1)/b)+(b-1) := by
    rw [mul_add,mul_one] at div
    omega
  nlinarith only [Nat.mul_lt_mul_of_pos_left cost bp,Nat.mul_le_mul_left a floor.le,
    Nat.mul_le_mul_left (12*u) rounded]

theorem ng_small (band : LantanaBand d j a D (k-2) q)
    (low : 2*D<3*2^a) (big : 5≤k) :
    3*q≤2^k ∧ (9≤k → 7*q≤2*2^k) := by
  have gap := (lantana_interval band.legal band.pos band.sum band.room band.large).resolve_right
    low.not_ge
  have sq := Nat.pow_le_pow_left gap.le 2
  have eq : 2^k=4*2^(k-2) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le (by omega : 2≤k)]
  have approx : 1024*q<289*2^k+1024 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((2^a)^2))
    rw [eq]
    nlinarith only [Nat.mul_le_mul_left (2^(k-2)) sq,band.above]
  have size : 32≤2^k := Nat.pow_le_pow_right (by decide : 0<2) big
  refine ⟨by omega,fun large => ?_⟩
  have size' : 512≤2^k := Nat.pow_le_pow_right (by decide : 0<2) large
  omega

#print axioms ng_gain
#print axioms ng_small

end FiveSeedForest
