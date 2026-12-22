import FuchsiaTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fuchsia_not_one (H : Fuchsia D Y w u z)
    (vr : v%4=0) (lr : L%4=1) (val : z=1+2^v+2^L*s) : s≠1 := by
  intro one
  have wm := H.even
  have vm : 2^v%15=1 := by rw [nerine_cycle,vr];rfl
  have lm : 2^L%15=2 := by rw [nerine_cycle,lr];rfl
  have md := H.zm
  rw [Nat.ModEq,Nat.mul_mod 2 (2^w),nerine_cycle w] at md
  rw [one,mul_one] at val
  rcases (by omega : w%4=0 ∨ w%4=2) with eq|eq <;> rw [eq] at md <;> norm_num at md <;> omega

#print axioms fuchsia_not_one

end FiveSeedForest
