import UlmusEstimate

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem ulmus_carry {Z : ℕ} (zp : 0<Z) (dec : d=a+Z*Y) (le : a≤Z)
    (pd : p∣R) (unit : ¬(p:ℤ)∣δ) (bound : δ.natAbs≤U*Z)
    (md : (R:ℤ)*d ≡ δ [ZMOD (Z:ℤ)*ξ]) :
    ∃ β : ℤ, ¬(p:ℤ)∣β ∧ β.natAbs≤U+R ∧ (R:ℤ)*Y ≡ β [ZMOD ξ] := by
  obtain ⟨k,eq⟩ := md.dvd
  let β : ℤ := (R:ℤ)*Y+ξ*k
  have link : δ=(R:ℤ)*a+Z*β := by
    rw [dec] at eq
    push_cast at eq
    unfold β
    linear_combination eq
  refine ⟨β,?_,?_,?_⟩
  · intro bad
    apply unit
    rw [link]
    have pr : (p:ℤ)∣R := by exact_mod_cast pd
    exact dvd_add (dvd_mul_of_dvd_left pr _) (dvd_mul_of_dvd_right bad _)
  · have aux := Int.natAbs_sub_le δ ((R:ℤ)*a)
    rw [show δ-(R:ℤ)*a=Z*β by rw [link];ring,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast] at aux
    apply Nat.le_of_mul_le_mul_right _ zp
    rw [mul_comm β.natAbs,add_mul]
    exact aux.trans (Nat.add_le_add bound (Nat.mul_le_mul_left R le))
  rw [Int.modEq_iff_dvd,show β-(R:ℤ)*Y=ξ*k by unfold β;ring]
  exact dvd_mul_right _ _

theorem ulmus_shift {Z : ℕ} (zp : 0<Z) (dp : 0<d) (pd : p∣R)
    (unit : ¬(p:ℤ)∣δ) (bound : δ.natAbs≤U*Z)
    (md : (R:ℤ)*d ≡ δ [ZMOD (Z:ℤ)*ξ]) :
    ∃ β : ℤ, ¬(p:ℤ)∣β ∧ β.natAbs≤U+R ∧ (R:ℤ)*(((d-1)/Z:ℕ):ℤ) ≡ β [ZMOD ξ] := by
  have le := Nat.mod_lt (d-1) zp
  have eq := Nat.div_add_mod (d-1) Z
  exact ulmus_carry (a:=(d-1)%Z+1) zp (by omega) (by omega) pd unit bound md

#print axioms ulmus_carry
#print axioms ulmus_shift

end FiveSeedForest
