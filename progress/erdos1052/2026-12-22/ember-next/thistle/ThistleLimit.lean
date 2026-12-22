import ThistleInverse

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem thistle_limit (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (large : 1<A) (size : A≤2^p) (cap : 4*p+g≤u)
    (dv : 2^l∣A-1) (lt : l+4≤p) (low : l≤v) : 3*l<m := by
  by_contra! cube
  have t := T.time
  have s := H.scale
  have gp := H.gap
  have am : A ≡ d [MOD 2^m] := by
    apply (Nat.modEq_iff_dvd' (by have := T.split;omega : A≤d)).mpr
    rw [T.split,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have hit : A*q ≡ 1 [MOD 2^m] := by
    apply (am.mul_right q).trans
    rw [←H.lower.first]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  obtain ⟨b,bd,eq,inv⟩ := thistle_inverse large size (by omega : 2*p<m) cube dv
  have odd : Odd A := by
    have val : A%2=d%2 := am.of_dvd (dvd_pow_self 2 (by omega : m≠0))
    exact Nat.odd_iff.mpr (by have := H.eight;omega)
  have same := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right m).symm
    (inv.trans hit.symm)
  have eqb := same.eq_of_lt_of_lt bd H.upper
  have q3 := thistle_three H T
  have r3 : (A-1)%3=0 := by have := T.phase;omega
  rw [eqb] at eq
  have con := congrArg (· % 3) eq
  rw [Nat.mul_mod,q3,mul_zero,Nat.zero_mod,Nat.add_mod,Nat.pow_mod,r3] at con
  norm_num at con

#print axioms thistle_limit

end FiveSeedForest
