import NerinePrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_shift (H : NettleUpper e d f x j h q) (split : j-x=i+c) :
    (d-1)/2^i+2^c*f = 2^c*2^(x+1)+(q-1)/2^i := by
  have b := H.big
  have qp : 0<q := by have := H.oq;omega
  have ex := H.ex
  have lt := H.lt
  have eq : 2*2^j=2^(j-x)*2^(x+1) := by
    rw [←pow_add,show j-x+(x+1)=j+1 by omega,pow_succ']
  rw [eq,split,pow_add,mul_assoc,mul_assoc] at ex
  have rel : d-1+2^i*(2^c*f)=q-1+2^i*(2^c*2^(x+1)) := by omega
  have p : 0<2^i := by positivity
  have same := congrArg (· / 2^i) rel
  rw [Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,add_comm ((q-1)/2^i)] at same
  exact same

theorem nerine_floor (n : ℕ) (kp : 0<X) : n/X*X≤n ∧ n<(n/X+1)*X := by
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul kp).mp (by omega)⟩

#print axioms nerine_shift
#print axioms nerine_floor

end FiveSeedForest
