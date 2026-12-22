import IxoraLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ixora_high (legal : Ivy (d-1)) (pos : 0<d) (oq : q%8=1)
    (qv : q=1+2^i*z) (oz : z%2=1) (dm : d ≡ 1 [MOD 2^i])
    (main : 2^u*d^2+1 ≡ d*q [MOD 2^j]) (room : 3*u≤j)
    (far : 244≤ i) (gap : i+7≤u) (small : 128*q<2^u) (hi : u<2*i) : False := by
  let F := 1+2^u-2^i*z
  have low : F+2^i*z=1+2^u := by unfold F;omega
  have linear := ixora_linear main dm (by omega : 2*i+2≤j) (by omega)
  have lift := ixora_lift oz qv (by omega : i+2≤u) (by omega) low
  have cop := (Nat.coprime_two_right.mpr (show Odd q from Nat.odd_iff.mpr (by omega))).pow_right
    (2*i+2)
  have hit := Nat.ModEq.cancel_right_of_coprime cop.symm (linear.trans lift.symm)
  let l := 2*i-1
  have time : l+1=2*i := by unfold l;omega
  have bd := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
  have pp : 0<2^i*z := by
    have : 0<z := by omega
    positivity
  rw [show 2*i+2=l+3 by omega,←time,pow_succ' (2:ℕ) l] at hit
  exact (iris_block legal pos (by omega) hit).not_ge (by omega)

#print axioms ixora_high

end FiveSeedForest
