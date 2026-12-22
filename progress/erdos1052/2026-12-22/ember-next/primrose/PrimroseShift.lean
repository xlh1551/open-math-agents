import PrimroseChoose

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {ξ δ : ℤ} {J : ℕ}

theorem primrose_shift (odd : Odd D) (left : Primrose D d J ξ i x)
    (right : Primrose D d J ξ (i+h) y) : x ≡ 2^h*y [MOD D] := by
  have both := left.residue.trans right.residue.symm
  rw [pow_add,mul_assoc] at both
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right i)
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact both

theorem primrose_equal (odd : Odd D) (left : Primrose D d J ξ i z)
    (right : Primrose D d J ξ (i+h) z) : D∣2^h-1 := by
  have eq := primrose_shift odd left right
  have co := left.cop
  have base : 1 ≡ 2^h [MOD D] := by
    apply Nat.ModEq.cancel_left_of_coprime co
    rw [mul_one,mul_comm z]
    exact eq
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow h 2 (by decide))).mp base

theorem primrose_bits (left : Primrose D d J ξ i x)
    (right : Primrose D d J ξ j y) (li : i+m≤J) (lj : j+m≤J)
    (same : (d-1)/2^i%2^m=(d-1)/2^j%2^m) : x ≡ y [MOD 2^m] := by
  have hx := left.bits.of_dvd (pow_dvd_pow 2 (by omega : m≤J-i))
  have hy := right.bits.of_dvd (pow_dvd_pow 2 (by omega : m≤J-j))
  have yy : (d-1)/2^i ≡ (d-1)/2^j [MOD 2^m] := same
  exact Nat.ModEq.add_left_cancel' (D*((d-1)/2^i))
    ((hx.trans hy.symm).trans ((yy.symm.mul_left D).add_right y))

#print axioms primrose_shift
#print axioms primrose_equal
#print axioms primrose_bits

end FiveSeedForest
