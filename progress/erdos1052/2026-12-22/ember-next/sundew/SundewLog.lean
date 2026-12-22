import SundewCosts

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sundew_linear (n : ℕ) : 324*n+29≤29*2^n+900 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases sm : n<4
    · interval_cases n <;> decide
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤n by omega)
    rw [pow_succ]
    omega

theorem sundew_log (x : ℕ) : 324*Nat.log 2 (x+1)≤29*x+900 := by
  have := sundew_linear (Nat.log 2 (x+1))
  have := Nat.pow_log_le_self 2 (by omega : x+1≠0)
  omega

theorem sundew_product (ap : 2≤a) (cap : a≤(s+2)*(2*g+3)*(x+1)) :
    Nat.log 2 a≤Nat.log 2 s+Nat.log 2 (2*g+3)+Nat.log 2 (x+1)+3 := by
  have ss := Nat.lt_pow_succ_log_self (by decide : 1<2) s
  have high : s+2<2^(Nat.log 2 s+1+1) := by
    rw [pow_succ _ (Nat.log 2 s+1)]
    rw [pow_succ] at ss
    rw [pow_succ]
    omega
  have gp := Nat.lt_pow_succ_log_self (by decide : 1<2) (2*g+3)
  have xp := Nat.lt_pow_succ_log_self (by decide : 1<2) (x+1)
  have bound := (cap.trans (Nat.mul_le_mul_right (x+1) (Nat.mul_le_mul high.le gp.le))).trans_lt
    (Nat.mul_lt_mul_of_pos_left xp (by positivity))
  rw [←pow_add,←pow_add] at bound
  have := Nat.log_lt_of_lt_pow (by omega : a≠0) bound
  omega

#print axioms sundew_linear
#print axioms sundew_log
#print axioms sundew_product

end FiveSeedForest
