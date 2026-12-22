import SycamoreSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sycamore_mismatch (eq : R+A*T=A*(1+T^2+A^2*2^u))
    (pm : A%15=1) (rm : R%15=1) (odd : Odd u) : False := by
  have md := congrArg (· % 3) eq
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod A (1+T^2+A^2*2^u),show A%3=1 by omega,
    show R%3=1 by omega,one_mul,one_mul,Nat.mod_mod,
    Nat.add_mod (1+_),Nat.add_mod 1 (T^2),Nat.mul_mod,sweetpea_two odd,
    Nat.pow_mod A,Nat.pow_mod T,show A%3=1 by omega] at md
  have := Nat.mod_lt T (by decide : 0<3)
  interval_cases T%3 <;> norm_num at md

#print axioms sycamore_mismatch

end FiveSeedForest
