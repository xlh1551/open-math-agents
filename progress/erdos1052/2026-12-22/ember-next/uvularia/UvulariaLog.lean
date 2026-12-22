import TuberoseMultiplier

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem uvularia_linear (n : ℕ) : 18*n+1≤2^n+59 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases sm : n<5
    · interval_cases n <;> decide
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤n by omega)
    rw [pow_succ]
    omega

theorem uvularia_log (x : ℕ) : 18*Nat.log 2 (x+1)≤x+59 := by
  have := uvularia_linear (Nat.log 2 (x+1))
  have := Nat.pow_log_le_self 2 (by omega : x+1≠0)
  omega

theorem uvularia_wrap (ap : 2≤a) (st : s=w/(g+t+1)) (time : a≤w+t) (tb : t≤x+g+2)
    (rate : 18*Nat.log 2 s≤840+5*(x+3)) :
    3*Nat.log 2 a≤x+3*Nat.log 2 (2*g+3)+161 := by
  have prod := sundew_product ap (sundew_envelope st time tb)
  have log := uvularia_log x
  omega

#print axioms uvularia_linear
#print axioms uvularia_log
#print axioms uvularia_wrap

end FiveSeedForest
