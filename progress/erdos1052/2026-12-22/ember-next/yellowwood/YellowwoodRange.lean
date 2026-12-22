import YellowwoodClose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def yellowCut (w y : ℕ) := 3*w+y-yellowK (2*w)

theorem yellow_room (late : yellowCut w y<s) (short : r≤2*w) :
    w+y≤s ∧ w+y+r≤s+yellowK r := by
  have := yellow_params short
  unfold yellowCut at late
  omega

theorem yellow_span (hi : l<2^w) (dy : D<2^y) (E i : ℕ) :
    E+D*l<E+D*i+2^(w+y) := by
  have bd : D*l<2^(w+y) := by
    rw [add_comm,pow_add]
    exact (Nat.mul_le_mul_left D hi.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right dy (by positivity))
  omega

theorem yellow_log (one : YlangRow e d s r q k z) (two : YlangRow f x u v p l z)
    (span : f<e+2^b) (room : b≤s) : u≤s+1 := by
  have hi : e<2^(s+1) := by rw [one.scale];exact Nat.lt_pow_succ_log_self (by decide) _
  have lo : 2^u≤f := by rw [two.scale];exact Nat.pow_log_le_self 2 two.odd.pos.ne'
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show b≤s+1 by omega)
  have lt : 2^u<2^(s+1+1) := by rw [pow_succ 2 (s+1)];omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt)

theorem yellow_step (step : YlangStep D a) (dy : D<2^y) : a≤y := by
  obtain ⟨o,odd,eq⟩ := step
  have le : 2^a≤D := by rw [eq];exact Nat.le_mul_of_pos_right _ odd.pos
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (le.trans_lt dy)).le

#print axioms yellow_room
#print axioms yellow_span
#print axioms yellow_log
#print axioms yellow_step

end FiveSeedForest
