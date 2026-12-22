import OreganoBox

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_power (box : OreganoBox (T+1) R N k W α h) (np : 0<N) (len : 2*n≤N) :
    OreganoBox (T+1) R N k W ((T:ℤ)^n*α) (2*h) := by
  constructor
  · rw [mul_left_comm (2*W)]
    exact sedge_power box.1 np len
  rw [mul_left_comm (R:ℤ),mul_left_comm (2*W^2)]
  exact sedge_power box.2 np len

theorem oregano_radius (box : OreganoBox (T+1) R N k W α h) (np : 2≤N)
    (bm : B≤W^2) (sq : R^2=B*T) :
    OreganoBox (T+1) R N k W ((R:ℤ)*α) (2*W*h) := by
  constructor
  · exact sedge_mono box.2 (by nlinarith [Nat.zero_le (W^2*h)])
  have mid := sedge_power box.1 (by omega) (show 2*1≤N by omega)
  rw [pow_one] at mid
  have fin := sedge_scale (B:ℤ) mid
  rw [Int.natAbs_natCast,←mul_assoc (B:ℤ)] at fin
  have sq' : (R:ℤ)^2=(B:ℤ)*T := by exact_mod_cast sq
  rw [←mul_assoc,←pow_two,sq']
  apply sedge_mono fin
  exact (Nat.mul_le_mul_right _ bm).trans (le_of_eq (by ring))

#print axioms oregano_power
#print axioms oregano_radius

end FiveSeedForest
