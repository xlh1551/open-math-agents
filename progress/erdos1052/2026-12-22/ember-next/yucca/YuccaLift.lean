import YuccaInverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yucca_lift (oq : Odd q) (main : 2^u*d^2+1 ≡ d*q [MOD 2^u*2^u])
    (other : 2^u*x^2+1 ≡ x*q [MOD 2^u*2^u]) : d ≡ x [MOD 2^u*2^u] := by
  have cop := ((Nat.coprime_two_right.mpr oq).pow_right u).symm
  have low := Nat.ModEq.cancel_right_of_coprime cop
    ((yucca_low main).trans (yucca_low other).symm)
  have high := ((low.pow 2).mul_left' (2^u)).add_right 1
  exact Nat.ModEq.cancel_right_of_coprime (cop.mul_left cop)
    ((main.symm.trans high).trans other)

theorem yucca_legal (legal : Ivy (d-1)) (dp : 0<d) (xp : 0<x) (bound : x<2^u*2^u)
    (same : d ≡ x [MOD 2^u*2^u]) : yuccaBits (u+u) (x-1)=true := by
  rw [←pow_add] at same
  have pred : d-1 ≡ x-1 [MOD 2^(u+u)] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel dp,Nat.sub_add_cancel xp]
  have hit := ivy_base legal (u+u)
  unfold Nat.ModEq at pred
  rw [pred] at hit
  have bits := yucca_bits hit
  rw [←pow_add] at bound
  rwa [Nat.mod_eq_of_lt (show x-1<2^(u+u) by omega)] at bits

#print axioms yucca_lift
#print axioms yucca_legal

end FiveSeedForest
