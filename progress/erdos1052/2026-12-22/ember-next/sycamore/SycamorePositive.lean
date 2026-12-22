import SycamoreMismatch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sycamore_positive (H : Sweetpea e d j h u g m q)
    (lo : u<2*w) (hi : w≤u) (md : d ≡ A [MOD 2^w]) (ap : 0<A) (size : A≤2^p) :
    w≤3*p+g+2 := by
  by_contra! far
  have odd := H.odd
  have scale := H.scale
  have room := H.room
  have gap := H.gap
  have pos : 0<d := by have := H.lower.big;omega
  have small : 2*(A-1)<2^w := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤w by omega)
    rw [pow_succ] at this
    omega
  have pm := sycamore_separator H.legal pos ap small md
  have qm := (sweetpea_margin H (by omega)).1
  let T := A*q-1
  have val : A*q=T+1 := (Nat.sub_add_cancel (Nat.mul_pos ap (by omega : 0<q))).symm
  have main := H.lower.main.of_dvd (pow_dvd_pow 2 (show w+u≤j by omega))
  rw [pow_add] at main
  obtain ⟨dv,hit⟩ := sycamore_step main (pow_dvd_pow 2 hi) md val
  obtain ⟨R,eq,rp,bound⟩ := sycamore_size val H.upper ap size scale
  have sq : 2^u∣(2^w)^2 := by rw [←pow_mul];exact pow_dvd_pow 2 (by omega)
  have cop := (Nat.coprime_two_right.mpr (show Odd q from Nat.odd_iff.mpr (by omega))).pow_right
    (w+u)
  rw [pow_add] at cop
  have same := Nat.ModEq.cancel_right_of_coprime cop.symm
    (hit.trans (sycamore_cubic dv sq val eq).symm)
  rw [←pow_add] at same
  have rm : R%15=1 := by
    apply sycamore_separator H.legal pos rp _ same
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 3*p+u+g+1+1≤w+u by omega)
    rw [pow_succ] at this
    omega
  exact sycamore_mismatch eq pm rm odd

#print axioms sycamore_positive

end FiveSeedForest
