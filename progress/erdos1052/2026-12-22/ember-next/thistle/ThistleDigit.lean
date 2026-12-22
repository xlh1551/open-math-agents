import ThistleSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_digit (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (le : i≤j) (lim : i≤n) (cut : i≤v+3) :
    Y-1 ≡ (d-1)*(d^2+d+1)+2^v [MOD 2^i] := by
  have dm : d ≡ 1 [MOD 8] := H.eight
  have od : Odd d := Nat.odd_iff.mpr (by have := H.eight;omega)
  have am : A ≡ d [MOD 2^i] := by
    apply (Nat.modEq_iff_dvd' (by have := T.split;omega : A≤d)).mpr
    rw [T.split,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 lim) _
  have top := (am.pow 2).mul (thistle_square H.lower.below le)
  have rem := ((thistle_square_eight T.ox).trans dm.symm).mul_left' (2^v)
  have dv : 2^i ∣ 2^v*8 := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    exact pow_dvd_pow 2 cut
  have eq := top.add (rem.of_dvd dv)
  rw [←T.id,show d^2*d^2+2^v*d=d*(d^3+2^v) by ring] at eq
  have hit := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr od).pow_right i).symm eq
  apply Nat.ModEq.add_right_cancel' 1
  have id : (d-1)*(d^2+d+1)+2^v+1=d^3+2^v := by
    have h1 := Nat.sub_add_cancel od.pos
    nlinarith only [congrArg (· * (d^2+d+1)) h1]
  rwa [id,Nat.sub_add_cancel T.oy.pos]

#print axioms thistle_digit

end FiveSeedForest
