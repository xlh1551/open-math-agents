import IxoraLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixora_lift (oz : z%2=1) (qv : q=1+2^i*z)
    (gap : i+2≤u) (ip : 2≤ i) (low : F+2^i*z=1+2^u) :
    (F+2^(2*i))*q ≡ 1+2^u [MOD 2^(2*i+2)] := by
  have sqr : z^2 ≡ 1 [MOD 4] := by
    obtain ⟨a,rfl⟩ := Nat.odd_iff.mpr oz
    rw [show (2*a+1)^2=4*(a^2+a)+1 by ring]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _)
  have sq := sqr.mul_left' (2^(2*i))
  rw [mul_one,show 2^(2*i)*4=2^(2*i+2) by rw [pow_add];rfl] at sq
  have a : 2^(2*i+2)∣2^(2*i)*2^i*z := by
    rw [←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have b : 2^(2*i+2)∣2^u*2^i*z := by
    rw [←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  apply Nat.ModEq.add_right_cancel' (2^(2*i)*z^2)
  rw [show (F+2^(2*i))*q+2^(2*i)*z^2=1+2^u+2^(2*i)+(2^(2*i)*2^i*z+2^u*2^i*z) by
    rw [qv,show 2^(2*i)=(2^i)^2 by rw [mul_comm 2 i,pow_mul]]
    nlinarith only [low,congrArg (fun t : ℕ => t*(2^i*z)) low]]
  have remove := (Nat.modEq_zero_iff_dvd.mpr (dvd_add a b)).add_left (1+2^u+2^(2*i))
  rw [add_zero] at remove
  exact remove.trans (sq.symm.add_left _)

#print axioms ixora_lift

end FiveSeedForest
