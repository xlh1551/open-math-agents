import YamConflict

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W : ℕ}

theorem yam_fourth (wp : 4≤W)
    (sum : N+16*W^2+5=128*W^4+64*W^3+8*W) :
    N^2*W<(128*W^4)^2*(W+1) ∧ (128*W^4)^2*(W+1)<(N+1)^2*W := by
  have id : N^2+80*W+896*W^3=128^2*W^7*(W+1)+25+224*W^2 := by
    nlinarith only [congrArg (fun x : ℕ => x^2) sum,congrArg ((32*W^2+10)*·) sum]
  have lo : N^2<128^2*W^7*(W+1) := by
    nlinarith only [id,wp,Nat.mul_le_mul_left (W^2) wp]
  have hi : 128^2*W^7*(W+1)<(N+1)^2 := by
    nlinarith only [id,sum,Nat.mul_le_mul_left (W^3) wp,Nat.mul_le_mul_left W wp,Nat.zero_le (W^3)]
  have eq : (128*W^4)^2*(W+1)=128^2*W^7*(W+1)*W := by ring
  rw [eq]
  exact ⟨Nat.mul_lt_mul_of_pos_right lo (by omega),Nat.mul_lt_mul_of_pos_right hi (by omega)⟩

#print axioms yam_fourth

end FiveSeedForest
