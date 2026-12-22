import SpireaCubic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spirea_exclude (legal : Ivy (d-1)) (dp : 0<d) (odd : Odd t)
    (wp : 0<w) (cap : 2*(a^2+2^t)<2^w)
    (main : 2^t*(2^w)^2*d^2+1 ≡ d*(1+a*2^w) [MOD (2^w)^3]) : False := by
  have ox : 2∣2^w := dvd_pow_self _ wp.ne'
  have oq : Odd (1+a*2^w) := Nat.odd_iff.mpr (by have := dvd_mul_of_dvd_right ox a;omega)
  have cop := ((Nat.coprime_two_right.mpr oq).symm.pow_left w).pow_left 3
  let Y := (a^2+2^t)*2^w-a
  have le : a≤(a^2+2^t)*2^w := (show a≤a^2+2^t by
      by_cases p : a=0
      · omega
      have := Nat.le_mul_of_pos_right a (show 0<a by omega)
      exact (show a≤a^2 by rw [pow_two]; exact this).trans (Nat.le_add_right _ _)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have eq : Y+a=(a^2+2^t)*2^w := Nat.sub_add_cancel le
  rw [add_comm _ 1] at main
  have md := spirea_cubic cop eq main.symm
  have cut : d-1 ≡ 2^w*Y [MOD 2^(w*3)] := by
    apply Nat.ModEq.add_left_cancel' 1
    rwa [Nat.add_sub_of_le dp,pow_mul]
  have sm : 2*(2^w*Y)<2^(w*3) := by
    rw [pow_mul,mul_left_comm,pow_succ' (2^w) 2]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    have := Nat.mul_lt_mul_of_pos_right cap (by positivity : 0<2^w)
    rw [mul_assoc 2,←pow_two (2^w)] at this
    omega
  exact spirea_modulo odd eq (spirea_isolate legal cut sm)

#print axioms spirea_exclude

end FiveSeedForest
