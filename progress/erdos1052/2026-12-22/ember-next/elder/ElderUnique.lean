import ElderBlocks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem elder_unique (main : d^2+B ≡ d*q [MOD 2^j])
    (root : E^2+B ≡ E*q [MOD 2^m]) (le : m≤j) (mp : 0<m)
    (od : d%2=1) (oe : E%2=1) (oq : q%2=1) : d ≡ E [MOD 2^m] := by
  let K := d+E+(2^m-1)*q
  have ev := dvd_pow_self 2 mp.ne'
  have one : (2^m-1)*q%2=1 := by
    have pp : 0<2^m := by positivity
    rw [Nat.mul_mod,oq,show (2^m-1)%2=1 by omega]
  have ok : Odd K := Nat.odd_iff.mpr (by unfold K;omega)
  have line : K+q=d+E+2^m*q := by
    have pp : 0<2^m := by positivity
    unfold K
    rw [add_assoc (d+E),←Nat.succ_mul,show Nat.succ (2^m-1)=2^m by omega]
  have step : K*d ≡ K*E [MOD 2^m] := by
    apply Nat.ModEq.add_right_cancel' (B+E*q+d*q)
    rw [show K*d+(B+E*q+d*q)=d^2+B+(d*E+E*q)+2^m*(q*d) by
          nlinarith only [congrArg (fun t : ℕ => t*d) line],
        show K*E+(B+E*q+d*q)=E^2+B+(d*E+d*q)+2^m*(q*E) by
          nlinarith only [congrArg (fun t : ℕ => t*E) line]]
    have a : 2^m*(q*d) ≡ 2^m*(q*E) [MOD 2^m] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
    apply Nat.ModEq.add _ a
    apply ((main.of_dvd (pow_dvd_pow 2 le)).add_right _).trans
    rw [show d*q+(d*E+E*q)=E*q+(d*E+d*q) by ring]
    exact root.symm.add_right _
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr ok).pow_right m).symm step

#print axioms elder_unique

end FiveSeedForest
