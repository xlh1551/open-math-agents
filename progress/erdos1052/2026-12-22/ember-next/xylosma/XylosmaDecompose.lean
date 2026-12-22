import XylosmaInterval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem xylosma_decompose (wp : 0<W) (zp : 0<z) (close : z^3≤2*W) (hp : 2≤H)
    (nv : N+z^2=8*W^2+4*W*z) (pv : p+N+1=H*(8*W^2)) :
    ∃ Y, Y+2*W+z=H*(2*W) ∧ p+1=4*W*Y+z^2 ∧ p/(2*W)=2*Y := by
  have zs := (Nat.pow_le_pow_right zp (by decide : 2≤3)).trans close
  have zl : z≤2*W := (show z≤z^2 by rw [sq];exact Nat.le_mul_of_pos_right _ zp).trans zs
  let Y := H*(2*W)-(2*W+z)
  have eq : Y+(2*W+z)=H*(2*W) := Nat.sub_add_cancel (by nlinarith)
  have sum : p+1=4*W*Y+z^2 := by nlinarith only [nv,pv,congrArg (4*W*·) eq]
  refine ⟨Y,by omega,sum,?_⟩
  have pos : 0<z^2 := by positivity
  have cut : p=z^2-1+2*W*(2*Y) := by rw [show 2*W*(2*Y)=4*W*Y by ring];omega
  rw [cut,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega : z^2-1<2*W),zero_add]

#print axioms xylosma_decompose

end FiveSeedForest
