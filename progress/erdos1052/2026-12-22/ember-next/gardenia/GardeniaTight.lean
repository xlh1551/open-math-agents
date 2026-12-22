import GardeniaEquality

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_factor (large : 19≤s) : 21528*(s-12)≤2^s := by
  induction s,large using Nat.le_induction with
  | base => decide
  | succ s high ih => rw [pow_succ];omega

theorem gardenia_tight (large : 65536≤e) (width : u^2<(2*e-u)*g)
    (cap : g≤Nat.log 2 e-12) (small : Nat.log 2 e≤18 → g=3) :
    104*u<e := by
  have bound : 21528*g≤e := by
    by_cases early : Nat.log 2 e≤18
    · rw [small early];omega
    have hi := gardenia_factor (show 19≤Nat.log 2 e by omega)
    have lg := Nat.pow_log_le_self 2 (show e≠0 by omega)
    omega
  by_contra! no
  have step := width.trans_le (Nat.mul_le_mul_right _ (show 2*e-u≤207*u by omega))
  rw [sq,mul_comm 207,mul_assoc] at step
  have := lt_of_mul_lt_mul_left step (Nat.zero_le _)
  omega

#print axioms gardenia_factor
#print axioms gardenia_tight

end FiveSeedForest
