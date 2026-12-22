import EdelEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_ratio (le : 3*(t*a)≤b*s) :
    (16^t)^(10*a)≤(13^t)^(10*a)*(2^s)^b := by
  have frac : 16^10≤(13:ℕ)^10*2^3 := by decide
  have bd := Nat.pow_le_pow_left frac (t*a)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show 10*(t*a)=t*(10*a) by ring,
    pow_mul 16 t,pow_mul 13 t] at bd
  rw [←pow_mul (2:ℕ) s,mul_comm s b]
  exact bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))

theorem edel_card (size : 32≤M) (lo : 3*Nat.log 2 M≤t) (hi : t≤M)
    (le : 3*(t*a)≤b*Nat.log 2 M) :
    (edelBand M t).card^(10*a)≤2^(230*a)*M^b := by
  have step := Nat.pow_le_pow_left (edel_estimate size lo hi) (10*a)
  rw [mul_pow,mul_pow,←pow_mul (2:ℕ) 23,show 23*(10*a)=230*a by ring] at step
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(13^t)^(10*a))
  apply step.trans
  apply (Nat.mul_le_mul_left _ (edel_ratio le)).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (show M≠0 by omega)) b))

theorem edel_card_five (size : 32≤M) :
    (edelBand M (3*Nat.log 2 M)).card^10≤2^230*M^9 := by
  exact edel_card (a:=1) size (by omega) (by have := edel_room size;omega) (by omega)

theorem edel_card_wide (size : 32≤M) :
    (edelBand M (13*Nat.log 2 M/4)).card^40≤2^920*M^39 := by
  exact edel_card (a:=4) size (by omega) (by have := edel_room size;omega) (by omega)

#print axioms edel_ratio
#print axioms edel_card
#print axioms edel_card_five
#print axioms edel_card_wide

end FiveSeedForest
