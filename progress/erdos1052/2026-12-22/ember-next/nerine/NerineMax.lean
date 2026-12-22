import NerineScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_max (fac : e=p^2) (large : 0<e) (ht : 4*h≤e+1)
    (sc : 2*k+4*h=e+u) (hi : q≤2^(k+2))
    (dist : t*p≤q ∨ t*p≤2^u) (step : 2^b<t^2) :
    Nat.log 2 e+b+1≤max (2*u) (u+(e+4-4*h)) := by
  have scaled : 2^b*e<(t*p)^2 := by
    rw [mul_pow,←fac]
    exact Nat.mul_lt_mul_of_pos_right step large
  have lower := (Nat.mul_le_mul_left (2^b) (Nat.pow_log_le_self 2 large.ne')).trans_lt scaled
  rw [←pow_add,add_comm b] at lower
  have cmp : 2^(Nat.log 2 e+b)<2^max (2*u) (u+(e+4-4*h)) := by
    rcases dist with d|d
    · apply (lower.trans_le (Nat.pow_le_pow_left (d.trans hi) 2)).trans_le
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (lower.trans_le (Nat.pow_le_pow_left d 2)).trans_le
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp

#print axioms nerine_max

end FiveSeedForest
