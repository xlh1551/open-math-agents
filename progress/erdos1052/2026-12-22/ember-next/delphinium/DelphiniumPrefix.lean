import CelandineBounds

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem delphinium_first (wp : 0<W) (val : q=W+z) (zp : 0<z) (small : z^2≤W) :
    ∃ N : ℕ, N+1=4*W+2*z ∧ N^2*W<(4*W)^2*q ∧ (4*W)^2*q<(N+1)^2*W := by
  obtain ⟨N,ne⟩ := Nat.exists_eq_add_of_le (show 1≤4*W+2*z by omega)
  have id : N+1=4*W+2*z := by omega
  have lower : N^2<16*W*q := by
    nlinarith only [congrArg (fun a : ℕ => a^2) id,id,wp,small,
      congrArg (W*·) val,Nat.zero_le z]
  have upper : 16*W*q<(N+1)^2 := by
    rw [id,val]
    nlinarith only [show 0<z^2 by positivity]
  rw [show (4*W)^2*q=16*W*q*W by ring]
  exact ⟨N,id,Nat.mul_lt_mul_of_pos_right lower wp,Nat.mul_lt_mul_of_pos_right upper wp⟩

#print axioms delphinium_first

end FiveSeedForest
