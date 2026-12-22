import DogwoodEarly

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_tail (H : Sweetpea e d j h u g m q)
    (eq : d+L=2^(2*n)*Y) (small : L<2^(2*n)) (oy : Odd Y)
    (gap : L+2*A=A^2*q) (am : A%15=1) : False := by
  have dp := H.lower.big
  have ym := nerine_fifteen (tamarisk_tail H.legal (by omega) eq small oy)
  have yp := oy.pos
  have dm := nerine_fifteen H.legal
  have even := bell_even (j:=2*n) (by omega)
  have val := congrArg (· % 3) eq
  rw [Nat.mul_mod,even,show Y%3=1 by omega] at val
  have hit := congrArg (· % 3) gap
  rw [Nat.mul_mod (A^2),Nat.pow_mod,show A%3=1 by omega] at hit
  norm_num at hit
  have allowed := sweetpea_three H.legal (by omega) H.odd H.lower.first
  omega

theorem dog_odd (ox : Odd X) (vp : 0 < v) (eq : d*Y=X^2+2^v*B) : Odd Y := by
  have dv : 2∣2^v*B := dvd_mul_of_dvd_left (dvd_pow_self 2 vp.ne') _
  have hit := Nat.odd_iff.mp (show Odd (X^2) from ox.pow)
  have od : Odd (d*Y) := Nat.odd_iff.mpr (by omega)
  exact (Nat.odd_mul.mp od).2

#print axioms dog_tail
#print axioms dog_odd

end FiveSeedForest
