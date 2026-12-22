import XyrisBits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem xyris_square (n : ℕ) : 2*xyrisBits (n^2)≤xyrisBits n*(xyrisBits n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n=0
    · simp [z,xyris_zero]
    have step := ih (n/2) (by omega)
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with ev|od
    · rw [ev,mul_pow,xyris_pow,xyris_even]
      exact step
    rw [od,show (2*(n/2)+1)^2=2*(2*((n/2)^2+n/2))+1 by ring,xyris_odd,
      xyris_even,xyris_odd]
    nlinarith only [step,xyris_add ((n/2)^2) (n/2)]

theorem xyris_upper (lt : n<2^k) : xyrisBits n≤k := by
  induction k generalizing n with
  | zero => rw [show n=0 by omega,xyris_zero]
  | succ k ih =>
    by_cases z : n=0
    · rw [z,xyris_zero];omega
    rw [pow_succ] at lt
    have step := ih (show n/2<2^k by omega)
    rw [xyrisBits,if_neg z]
    omega

theorem xyris_ones (qj : 0<q) (j : ℕ) : j≤xyrisBits (q*2^j-1) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have pos : 0<q*2^j := by positivity
    rw [pow_succ,←mul_assoc,show q*2^j*2-1=2*(q*2^j-1)+1 by omega,xyris_odd]
    omega

#print axioms xyris_square
#print axioms xyris_upper
#print axioms xyris_ones

end FiveSeedForest
