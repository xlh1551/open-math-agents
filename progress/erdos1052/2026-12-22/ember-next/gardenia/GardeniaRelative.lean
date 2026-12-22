import GardeniaForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_power (large : 15≤s) : 10878*(s-12)≤2^s := by
  induction s,large using Nat.le_induction with
  | base => decide
  | succ s high ih => rw [pow_succ];omega

theorem gardenia_relative (high : 4*h≤e+1) (bad : e+15<4*h+Nat.log 2 e)
    (width : u^2<(2*e-u)*(e+4-4*h)) :
    32768≤e ∧ 74*u<e ∧ u^2<(2*e-u)*(Nat.log 2 e-12) := by
  have large : 15≤Nat.log 2 e := by omega
  have pos : 0<e := by
    by_contra! zero
    rw [show e=0 by omega,Nat.log_zero_right] at large
    omega
  have lg := Nat.pow_log_le_self 2 pos.ne'
  have lim := (gardenia_power large).trans lg
  have big := (Nat.pow_le_pow_right (by decide : 0<2) large).trans lg
  have bd := width.trans_le (Nat.mul_le_mul_left _ (show e+4-4*h≤Nat.log 2 e-12 by omega))
  refine ⟨big,?_,bd⟩
  by_contra! no
  have step := bd.trans_le (Nat.mul_le_mul_right _ (show 2*e-u≤147*u by omega))
  rw [sq,mul_comm 147,mul_assoc] at step
  have := lt_of_mul_lt_mul_left step (Nat.zero_le _)
  omega

#print axioms gardenia_power
#print axioms gardenia_relative

end FiveSeedForest
