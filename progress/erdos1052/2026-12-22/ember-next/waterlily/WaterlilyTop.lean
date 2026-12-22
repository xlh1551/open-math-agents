import WaterlilyEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem waterlily_top (scale : U=4*W) (lt : q<U) (pos : 0<q)
    (close : (U-q)^2≤U) (lv : L=2*(U+q)-1) :
    L^2*W<(2*U)^2*q ∧ (2*U)^2*q<(L+1)^2*W := by
  have wp : 0<W := by omega
  have val : (2*U)^2*q=16*U*q*W := by rw [scale];ring
  have id : (L+1)^2=16*U*q+4*(U-q)^2 := by
    have eq : L+1=2*(U+q) := by omega
    rw [eq]
    have h : U=q+(U-q) := by omega
    nlinarith only [congrArg (fun x : ℕ => x^2) h,congrArg (q*·) h]
  have small : L^2<16*U*q := by nlinarith only [id,close,show 4*U<2*L+1 by omega]
  have big : 16*U*q<(L+1)^2 := by
    have p : 0<(U-q)^2 := pow_pos (by omega : 0<U-q) 2
    omega
  rw [val]
  exact ⟨Nat.mul_lt_mul_of_pos_right small wp,Nat.mul_lt_mul_of_pos_right big wp⟩

#print axioms waterlily_top

end FiveSeedForest
