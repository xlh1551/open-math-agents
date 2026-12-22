import SycamoreFifteen

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sycamore_step (main : Y*d^2+1 ≡ d*q [MOD X*Y])
    (xy : X∣Y) (md : d ≡ A [MOD X]) (val : A*q=T+1) :
    X∣T ∧ d*q ≡ A^2*Y+1 [MOD X*Y] := by
  have base := main.of_dvd (dvd_mul_right X Y)
  have low : Y*d^2+1 ≡ 1 [MOD X] :=
    Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left xy _)
  have eq := (md.symm.mul_right q).trans (base.symm.trans low)
  rw [val] at eq
  have hit := (md.pow 2).mul_right' Y
  rw [mul_comm (d^2) Y] at hit
  exact ⟨Nat.add_modEq_right_iff.mp eq,main.symm.trans (hit.add_right _)⟩

#print axioms sycamore_step

end FiveSeedForest
