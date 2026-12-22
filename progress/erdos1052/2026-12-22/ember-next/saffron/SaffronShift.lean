import RueEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem saffron_round (dp : 1≤d) (ip : 0 < i) (link : d+1=2^i*x) :
    (d-1)/2^i+1=x := by
  have base : 2≤2^i := Nat.pow_le_pow_right (by decide : 0<2) ip
  have low := Nat.div_mul_le_self (d-1) (2^i)
  have high := (Nat.div_lt_iff_lt_mul (by omega : 0<2^i)).mp (Nat.lt_succ_self ((d-1)/2^i))
  rw [Nat.succ_mul] at high
  apply Nat.le_antisymm
  · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm];omega)
  by_contra! bad
  have h := Nat.mul_le_mul_left (2^i) (show (d-1)/2^i+2≤x by omega)
  rw [mul_add,mul_comm (2^i) ((d-1)/2^i)] at h
  omega

theorem saffron_step (dp : 1≤d) (vp : 1≤v) (link : d+1=2^v*x)
    (le : v ≤ i) : (d-1)/2^i=(x-1)/2^(i-v) := by
  have first := saffron_round dp vp link
  rw [show 2^i=2^v*2^(i-v) by rw [←pow_add,Nat.add_sub_of_le le],←Nat.div_div_eq_div_mul,
    Nat.eq_sub_of_add_eq first]

#print axioms saffron_round
#print axioms saffron_step

end FiveSeedForest
