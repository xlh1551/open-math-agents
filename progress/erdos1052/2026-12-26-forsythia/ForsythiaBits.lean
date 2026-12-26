import ForsythiaMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def frsBits (w i R : ℕ) : List ℕ :=
  if i<w ∨ (R<2^w ∧ 69 ≤ i ∧ i%4=1) then [0,1] else [0]

theorem frs_low (low : N=2^(t-2)+r) (le : i≤t-2) : N%2^i=r%2^i := by
  rw [low]
  exact Nat.add_modEq_right_iff.mpr (pow_dvd_pow 2 le)

theorem frs_child (tp : 68≤t) (tr : t%4=3) (low : N=2^(t-2)+r)
    (dep : w+2≤t-1) (hi : r<2^w) (i : ℕ) :
    ∃ z ∈ frsBits w i (N%2^i), N%2^(i+1)=N%2^i+2^i*z := by
  unfold frsBits
  split
  · exact lav_child N i
  next fixed =>
    have wi : w ≤ i := by omega
    have lt := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) wi)
    have ne : i≠t-2 := by
      intro eq
      have same := frs_low low eq.le
      rw [Nat.mod_eq_of_lt lt] at same
      exact fixed (Or.inr ⟨same.symm ▸ hi,by omega,by omega⟩)
    refine ⟨0,by simp,?_⟩
    rcases lt_or_gt_of_ne ne with less|more
    · have lt' := lt.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_succ i))
      rw [frs_low low (show i+1≤t-2 by omega),frs_low low less.le,
        Nat.mod_eq_of_lt lt',Nat.mod_eq_of_lt lt,mul_zero,add_zero]
    have cap : N<2^(t-2+1) := by
      have small := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show w≤t-2 by omega))
      rw [low,pow_succ' 2 (t-2)]
      omega
    have bound := cap.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show t-2+1 ≤ i by omega))
    have bound' := bound.trans_le (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_succ i))
    rw [Nat.mod_eq_of_lt bound',Nat.mod_eq_of_lt bound,mul_zero,add_zero]

#print axioms frs_low
#print axioms frs_child

end FiveSeedForest
