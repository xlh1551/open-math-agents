import ScillaBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tilia_parent (A V i : ℕ) : 2^(i+1)*V/A/2=2^i*V/A := by
  rw [Nat.div_div_eq_div_mul,mul_comm A,←Nat.div_div_eq_div_mul,pow_succ',mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem tilia_even (ap : 0<A) (small : A<2^l) (V : ℕ) :
    ∃ i, 1≤ i ∧ i≤l ∧ 2^i*V/A%2=0 := by
  by_contra! no
  have step (j : ℕ) (le : j≤l) : 2^j*V/A+1=2^j*(V/A+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have last := no (j+1) (by omega) le
      have prev := tilia_parent A V j
      have eq := ih (by omega)
      rw [show 2^(j+1)*(V/A+1)=2*(2^j*(V/A+1)) by rw [pow_succ',mul_assoc]]
      omega
  have val := step l le_rfl
  have lo := Nat.mul_div_le (2^l*V) A
  have upper : V+1≤(V/A+1)*A := (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self _)
  have push := Nat.mul_le_mul_left (2^l) upper
  nlinarith only [lo,push,small,congrArg (A*·) val]

#print axioms tilia_parent
#print axioms tilia_even

end FiveSeedForest
