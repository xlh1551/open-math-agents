import GladiolusIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {P : ℕ}

theorem glad_negative (H : Sweetpea e d j h u g m q)
    (val : q+P=2^u+1) (eq : d=1+2^n*X) (ox : Odd X) (dep : n+2≤u) :
    d ≡ 1+P+2^(2*n) [MOD 2^(2*n+2)] := by
  let z := 2^n*X
  have room := H.room
  have hit := glad_identity H (by omega : 2*n+2≤j) eq
  have tail : 2^(2*n+2)∣2^u*(d*z) := by
    apply dvd_trans (pow_dvd_pow 2 (show 2*n+2≤u+n by omega))
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have low : z^2 ≡ d*2^(2*n) [MOD 2^(2*n+2)] := by
    have sm : X^2 ≡ d [MOD 4] := by
      unfold Nat.ModEq
      have := nerine_eight ox
      have := H.eight
      omega
    have aux := sm.mul_right' (2^(2*n))
    unfold z
    rw [mul_pow,←pow_mul,mul_comm n 2,mul_comm (2^(2*n)),pow_add,mul_comm (2^(2*n)) (2^2)]
    exact aux
  have od : Odd d := Nat.odd_iff.mpr (by have := H.eight;omega)
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr od).pow_right (2*n+2)).symm
  apply Nat.ModEq.add_right_cancel' (d*q)
  rw [←mul_add,←mul_add,show 1+P+2^(2*n)+q=2+2^u+2^(2*n) by omega,mul_add d (2+2^u)]
  apply hit.trans
  exact ((Nat.add_modEq_left_iff.mpr tail).trans low).add_left _

theorem glad_isolate (H : Sweetpea e d j h u g m q)
    (val : q+P=2^u+1) (qp : 1<q) (eq : d=1+2^n*X)
    (ox : Odd X) (dep : n+2≤u) (wide : u+1≤2*n) : False := by
  have md := glad_negative H val eq ox dep
  let i := 2*n-1
  have pi : i+1=2*n := by unfold i;omega
  have hi : 2^u≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [←pi,add_assoc i,show 1+2=3 by decide,pow_succ' 2 i] at md
  have := iris_block H.legal H.lower.big.le (by omega : 0<1+P) md
  omega

#print axioms glad_negative
#print axioms glad_isolate

end FiveSeedForest
