import LindenDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

set_option exponentiation.threshold 10000 in
theorem linden_scale_distance (large : 2^4382*(M+1)^15≤s) :
    2^8733*(2*(M*s)^2+2)^15≤s^32 := by
  have pos : 0<s := lt_of_lt_of_le (by positivity) large
  have lo : (M*s)^2≤((M+1)*s)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ M)) _
  have hi : 0<((M+1)*s)^2 := by positivity
  have cap : 2*(M*s)^2+2≤4*((M+1)*s)^2 := by omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 15)).trans
  calc
    _ = (2^8763*(M+1)^30)*s^30 := by
      rw [mul_pow (4:ℕ),←pow_mul,mul_pow (M+1),←mul_assoc,
        show (4:ℕ)^15=2^30 by decide,←pow_add,←mul_assoc]
    _ ≤ (2^4382*(M+1)^15)^2*s^30 := by
      rw [mul_pow (2^4382),←pow_mul,←pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 8763≤4382*2)))
    _ ≤ s^2*s^30 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large 2)
    _ = s^32 := by rw [←pow_add]

theorem linden_distance (A : IvyInput e) (high : 2^s≤e) (large : 2^4382*(M+1)^15≤s)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    M*s*2^(c/2)<elmDistance d (2^c) := by
  have gap := linden_divisor A high (linden_scale_distance large) big dv proper upper
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow,←pow_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) gap

theorem linden_log_distance (A : IvyInput e) (large : 2^4382*(M+1)^15≤Nat.log 2 e)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    M*Nat.log 2 e*2^(c/2)<elmDistance d (2^c) := by
  have pos : 0<e := by
    by_contra! bad
    rw [show e=0 by omega] at proper
    norm_num at proper
    omega
  exact linden_distance A (Nat.pow_log_le_self _ pos.ne') large big dv proper upper

#print axioms linden_scale_distance
#print axioms linden_distance
#print axioms linden_log_distance

end FiveSeedForest
