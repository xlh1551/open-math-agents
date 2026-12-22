import LupineResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mim_factor (B A z : ℕ) :
    ∃ C, 0<C ∧ z+C=1+z^2+B*A^2 ∧ C≤(1+z)^2+B*A^2 := by
  have le : z≤z^2 := by nlinarith
  exact ⟨1+z^2+B*A^2-z,by omega,by omega,(Nat.sub_le _ _).trans (by nlinarith)⟩

theorem mim_identity (val : A*q=1+z) (shape : z+C=1+z^2+B*A^2) :
    A*C*q=1+z^3+B*(A^2+z*A^2) := by
  have line := congrArg ((1+z)*·) shape
  rw [mul_right_comm,val]
  nlinarith only [line]

#print axioms mim_factor
#print axioms mim_identity

end FiveSeedForest
