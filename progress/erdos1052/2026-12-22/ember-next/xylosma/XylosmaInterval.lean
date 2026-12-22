import WaterlilySquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem xylosma_interval (wp : 0<W) (zp : 0<z) (close : z^3≤2*W)
    (nv : N=8*W^2+4*W*z-z^2) :
    N+z^2=8*W^2+4*W*z ∧ N^2*W<(8*W^2)^2*(W+z) ∧
      (8*W^2)^2*(W+z)<(N+1)^2*W := by
  have zs := (Nat.pow_le_pow_right zp (by decide : 2≤3)).trans close
  have zl : z≤2*W := (show z≤z^2 by rw [sq];exact Nat.le_mul_of_pos_right _ zp).trans zs
  have le : z^2≤4*W*z := zs.trans (by nlinarith)
  have eq : N+z^2=8*W^2+4*W*z := by rw [nv,Nat.sub_add_cancel (by omega : z^2≤8*W^2+4*W*z)]
  have id : (8*W^2)^2*(W+z)+W*z^4=N^2*W+8*W^2*z^3 := by
    nlinarith only [congrArg (fun x : ℕ => W*x^2) eq,congrArg (fun x : ℕ => W*z^2*x) eq]
  have lo := Nat.mul_lt_mul_of_pos_left (by omega : z<8*W) (by positivity : 0<W*z^3)
  have high : 8*W^2≤N := by omega
  refine ⟨eq,by nlinarith only [lo,id],?_⟩
  nlinarith only [id,Nat.mul_le_mul_left (8*W^2) close,Nat.mul_le_mul_left (2*W) high,
    wp,Nat.zero_le (W*z^4)]

#print axioms xylosma_interval

end FiveSeedForest
