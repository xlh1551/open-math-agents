import BellflowerHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem calendula_window (large : 16384 ≤ Y)
    (lo : 14189*Y ≤ 16384*T) (hi : 16384*T ≤ 17377*Y) :
    3*(2*Y^2)+4 ≤ 4*(1+2*T^2) ∧ 8*(1+2*T^2) ≤ 9*(2*Y^2) := by
  have low := Nat.pow_le_pow_left lo 2
  have high := Nat.pow_le_pow_left hi 2
  have big := Nat.pow_le_pow_left large 2
  rw [mul_pow,mul_pow] at low high
  constructor <;> omega

theorem calendula_sign {R : ℤ} (large : 16384 ≤ Y)
    (lo : -(993:ℤ)*Y ≤ 16384*R) (hi : 16384*R ≤ 2195*Y) :
    3*(2*Y^2)+4 ≤ 4*(1+2*((Y:ℤ)-R).natAbs^2) ∧
    8*(1+2*((Y:ℤ)-R).natAbs^2) ≤ 9*(2*Y^2) := by
  have pos : 0 ≤ (Y:ℤ)-R := by omega
  have cast : (((Y:ℤ)-R).natAbs:ℤ)=(Y:ℤ)-R := by rw [Int.natCast_natAbs,abs_of_nonneg pos]
  exact calendula_window large (by omega) (by omega)

#print axioms calendula_window
#print axioms calendula_sign

end FiveSeedForest
