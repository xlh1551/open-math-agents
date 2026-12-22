import ThistleTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_square (low : d<2^j) (le : i≤j) : (2^j-d)^2 ≡ d^2 [MOD 2^i] := by
  have eq : (2^j-d)^2+2^j*(2*d)=d^2+2^j*2^j := by
    have add := Nat.sub_add_cancel low.le
    nlinarith only [congrArg (· ^ 2) add,congrArg (· * d) add]
  have dv : 2^j ≡ 0 [MOD 2^i] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 le)
  have left := (dv.mul_right (2*d)).add_left ((2^j-d)^2)
  have right := (dv.mul_right (2^j)).add_left (d^2)
  rw [eq,zero_mul,add_zero] at left
  rw [zero_mul,add_zero] at right
  exact left.symm.trans right

theorem thistle_square_eight (odd : Odd X) : X^2 ≡ 1 [MOD 8] := by
  change X^2%8=1
  rw [Nat.pow_mod]
  have h := Nat.odd_iff.mp odd
  have : X%8=1 ∨ X%8=3 ∨ X%8=5 ∨ X%8=7 := by omega
  rcases this with r|r|r|r <;> rw [r]

#print axioms thistle_square
#print axioms thistle_square_eight

end FiveSeedForest
