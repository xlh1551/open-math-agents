import LupineScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem lup_odd (sign : R=1 ∨ R= -1) (even : 2∣V) :
    ∃ z : ℤ, 2*((V:ℤ)-R)^2=4*z+2 := by
  obtain ⟨a,rfl⟩ := even
  push_cast
  rcases sign with rfl|rfl
  · exact ⟨2*(a:ℤ)^2-2*a,by ring⟩
  exact ⟨2*(a:ℤ)^2+2*a,by ring⟩

theorem lup_gap {Q : ℤ} (odd : Odd L) (four : 4∣X) (positive : 0<Q)
    (rem : ∃ z : ℤ,Q=X+4*z+2)
    (hit : (X:ℤ)*q ≡ Q [ZMOD L]) :
    2*(L:ℤ)+Q≤X*q ∨ 2*(L:ℤ)+X*q≤Q := by
  lift Q to ℕ using positive.le
  obtain ⟨z,hz⟩ := rem
  have xd : 4∣X*q := dvd_mul_of_dvd_left four _
  have two : X*q ≡ Q [MOD 2] := by unfold Nat.ModEq;omega
  have ne : X*q≠Q := by omega
  have h : X*q ≡ Q [MOD L] := Int.natCast_modEq_iff.mp (by rw [Nat.cast_mul];exact hit)
  have cmp := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr odd)).mp ⟨two,h⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · have lim := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) cmp.dvd'
    right
    exact_mod_cast (by omega : 2*L+X*q≤Q)
  have lim := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) cmp.symm.dvd'
  left
  exact_mod_cast (by omega : 2*L+Q≤X*q)

#print axioms lup_odd
#print axioms lup_gap

end FiveSeedForest
