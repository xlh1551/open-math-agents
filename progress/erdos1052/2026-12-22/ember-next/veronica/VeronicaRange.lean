import VeronicaDefect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem veronica_range (H : GingerRecord e d j h u g m q k)
    (low : 2^(a-1)≤A*e) (ac : A≤2^L) (near : u≤a+1) :
    a≤L+u-2 ∧ k<2^(L+3) := by
  have dist := H.dist
  have cap := H.witness.bound
  have le := low.trans (Nat.mul_le_mul_right e ac)
  have top := le.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self (by decide : 1<2) e) (by positivity))
  rw [←pow_add] at top
  have al := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp top
  refine ⟨by omega,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(a-1))
  apply (Nat.mul_le_mul_right k le).trans_lt
  rw [mul_assoc,←pow_add,show a-1+(L+3)=L+(a-1+3) by omega,pow_add 2 L]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  have up := Nat.pow_le_pow_right (by decide : 0<2) (by omega : u+1≤a-1+3)
  rw [pow_succ 2 u] at up
  have := Nat.one_le_pow u 2 (by decide)
  omega

#print axioms veronica_range

end FiveSeedForest
