import VioletForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- The number of ones in the base-two expansion. -/
def xyrisBits (n : ℕ) : ℕ :=
  if n=0 then 0 else xyrisBits (n/2)+n%2
termination_by n
decreasing_by omega

theorem xyris_zero : xyrisBits 0=0 := by rw [xyrisBits,if_pos rfl]

theorem xyris_even (n : ℕ) : xyrisBits (2*n)=xyrisBits n := by
  by_cases nil : n=0
  · rw [nil,mul_zero]
  rw [xyrisBits,if_neg (by omega),show 2*n/2=n by omega,show 2*n%2=0 by omega,add_zero]

theorem xyris_odd (n : ℕ) : xyrisBits (2*n+1)=xyrisBits n+1 := by
  rw [xyrisBits,if_neg (by omega),show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]

theorem xyris_pow (v n : ℕ) : xyrisBits (2^v*n)=xyrisBits n := by
  induction v with
  | zero => rw [pow_zero,one_mul]
  | succ v ih => rw [pow_succ',mul_assoc,xyris_even,ih]

theorem xyris_succ (n : ℕ) : xyrisBits (n+1)≤xyrisBits n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with ev|od
    · have he := xyris_even (n/2)
      have ho := xyris_odd (n/2)
      rw [←ev] at he ho
      omega
    have hl := ih (n/2) (by omega)
    have ho := xyris_odd (n/2)
    rw [←od] at ho
    rw [show n+1=2*(n/2+1) by omega,xyris_even,ho]
    omega

theorem xyris_add (a b : ℕ) : xyrisBits (a+b)≤xyrisBits a+xyrisBits b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases z : a=0
    · rw [z,zero_add,xyris_zero,zero_add]
    have step := ih (a/2) (by omega) (b/2)
    have next := xyris_succ (a/2+b/2)
    have aa : xyrisBits a=xyrisBits (a/2)+a%2 := by rw [xyrisBits,if_neg z]
    have bb : xyrisBits b=xyrisBits (b/2)+b%2 := by
      by_cases bz : b=0
      · simp [bz,xyris_zero]
      rw [xyrisBits,if_neg bz]
    rcases (show a+b=2*(a/2+b/2) ∨ a+b=2*(a/2+b/2)+1 ∨ a+b=2*(a/2+b/2+1) by omega)
      with ev|od|carry
    · rw [ev,xyris_even];omega
    · rw [od,xyris_odd];omega
    rw [carry,xyris_even]
    omega

#print axioms xyris_zero
#print axioms xyris_even
#print axioms xyris_odd
#print axioms xyris_pow
#print axioms xyris_succ
#print axioms xyris_add

end FiveSeedForest
