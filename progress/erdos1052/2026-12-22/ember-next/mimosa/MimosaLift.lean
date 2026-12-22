import MimosaIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mim_lift (main : B*d^2+1 ≡ d*q [MOD M])
    (oq : Nat.Coprime M q) (md : d ≡ A [MOD X])
    (val : A*q=1+z) (dv : X∣z) (shape : z+C=1+z^2+B*A^2)
    (room : M∣X^3) (deep : M∣B*X) : d ≡ A*C [MOD M] := by
  have zc : z ≡ 0 [MOD X] := Nat.modEq_zero_iff_dvd.mpr dv
  have aux := (md.pow 2).add (zc.symm.mul_right (A^2))
  rw [zero_mul,add_zero] at aux
  have step := (aux.mul_left' B).of_dvd deep
  have cube := room.trans (pow_dvd_pow_of_dvd dv 3)
  have add : 1 ≡ 1+z^3 [MOD M] := (Nat.add_modEq_left_iff.mpr cube).symm
  apply Nat.ModEq.cancel_right_of_coprime oq
  rw [mim_identity val shape]
  apply main.symm.trans
  rw [add_comm (B*d^2)]
  exact add.add step

theorem mim_zero (H : Sweetpea e d j h u g m q)
    (md : d ≡ A [MOD 2^w]) (le : w≤u) (ap : 0<A) :
    ∃ z, A*q=1+z ∧ 2^w∣z := by
  have inv : d*q ≡ 1 [MOD 2^w] := by
    rw [←H.lower.first]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ le) _)
  have qp : 0<q := by
    have hi := bell_quotient H
    have : 0<2^m := by positivity
    omega
  have pos : 1≤A*q := Nat.mul_pos ap qp
  have cmp := inv.symm.trans (md.mul_right q)
  exact ⟨A*q-1,(Nat.add_sub_of_le pos).symm,(Nat.modEq_iff_dvd' pos).mp cmp⟩

#print axioms mim_lift
#print axioms mim_zero

end FiveSeedForest
