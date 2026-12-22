import AniseChoose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem anise_pi_raw (pos : 0<N) (up : N<2^(t+1)) :
    N≤(t+1)*(anisePi N+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_mul,pow_succ']
  exact (anise_binomial pos).trans
    (Nat.mul_le_mul up (Nat.pow_le_pow_left up.le _))

theorem anise_pi (large : 2≤t) (low : 2^t≤N) (up : N<2^(t+1)) :
    N≤3*t*anisePi N := by
  have hi : 2≤N := (show 2≤2^2 by decide).trans
    ((Nat.pow_le_pow_right (by decide) large).trans low)
  have hp := anise_pi_pos hi
  calc
    _ ≤ (t+1)*(anisePi N+1) := anise_pi_raw (by omega) up
    _ ≤ (t+1)*(2*anisePi N) := Nat.mul_le_mul_left _ (by omega)
    _ = ((t+1)*2)*anisePi N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem anise_relative (low : 2^t≤N) (up : N<2^(t+1)) (zp : 0<Z) (cap : 2*Z≤t) :
    t*(zephyrSmall N Z).card ≤ 1843500*Z*anisePi N := by
  have hp := anise_pi (by omega : 2≤t) low up
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<t)
  rw [←mul_assoc t t,←pow_two]
  exact (anise_density low zp cap).trans ((Nat.mul_le_mul_right Z
    (Nat.mul_le_mul_left 614500 hp)).trans (le_of_eq (by ring)))

theorem anise_log (pos : 0<N) (zp : 0<Z) (cap : 2*Z≤Nat.log 2 N) :
    Nat.log 2 N*(zephyrSmall N Z).card ≤ 1843500*Z*Nat.count Nat.Prime (N+1) :=
  anise_relative (Nat.pow_log_le_self _ pos.ne') (Nat.lt_pow_succ_log_self (by decide) N)
    zp cap

#print axioms anise_pi_raw
#print axioms anise_pi
#print axioms anise_relative
#print axioms anise_log

end FiveSeedForest
