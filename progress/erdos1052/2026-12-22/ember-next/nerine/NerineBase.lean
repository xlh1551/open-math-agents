import MyrtleRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_eight (odd : Odd p) : p^2%8=1 := by
  have := Nat.odd_iff.mp odd
  rw [sq,Nat.mul_mod]
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;>
    rw [h]

theorem nerine_sign (pp : p.Prime) (odd : Odd p) (large : 361≤p^2) :
    2^(p^2/2) ≡ 1 [MOD 15*p] := by
  have first := jade_one (nerine_eight odd)
  have second := (myrtle_half pp pp odd odd (sq p) (show p=p+0 by omega)).1
  rw [Nat.zero_div,pow_zero] at second
  have cop : Nat.Coprime 15 p := by
    apply (pp.coprime_iff_not_dvd.mpr _).symm
    intro dv
    have h := Nat.le_of_dvd (by decide : 0<15) dv
    have := Nat.pow_le_pow_left h 2
    omega
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨first,second⟩

theorem nerine_far (odd : Odd p) (hm : x ≡ y [MOD 15*p])
    (he : x ≡ y [MOD 2^b]) (ne : x≠y) :
    x+2^b*(15*p)≤y ∨ y+2^b*(15*p)≤x := by
  have cop : Nat.Coprime (2^b) (15*p) :=
    (Nat.coprime_two_left.mpr ((show Odd (15:ℕ) by decide).mul odd)).pow_left _
  have hit := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨he,hm⟩
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨k,hk,eq⟩ := jade_difference l hit
    have := Nat.mul_le_mul_left (2^b*(15*p)) hk
    left;omega
  obtain ⟨k,hk,eq⟩ := jade_difference l hit.symm
  have := Nat.mul_le_mul_left (2^b*(15*p)) hk
  right;omega

#print axioms nerine_eight
#print axioms nerine_sign
#print axioms nerine_far

end FiveSeedForest
