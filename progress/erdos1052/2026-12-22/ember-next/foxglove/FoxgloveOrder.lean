import FoxgloveCarry

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fox_order (legal : Ivy V) (hl : 2≤l)
    (md : 4*(V+1) ≡ 2^l [MOD 2*2^l]) : (l-2)%4=0 := by
  have val := md.symm.le_of_lt_add (by have : 0<2^l := (by positivity);omega)
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' val).mp md.symm
  have eq : 4*(V+1)=2^l*(2*z+1) := by
    rw [show 2^l*(2*z+1)=2*2^l*z+2^l by ring];omega
  have pw : 2^l=4*2^(l-2) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le hl]
  rw [pw,mul_assoc] at eq
  exact lantana_ones legal (Nat.eq_of_mul_eq_mul_left (by decide : 0<4) eq)

theorem fox_square (rp : 4∣R) (eq : Y+1=R*(2*z+1)) :
    Y^2 ≡ 1+2*R [MOD 4*R] := by
  have a : 4*R∣(Y+1)^2 := by
    rw [eq,mul_pow]
    obtain ⟨a,ha⟩ := rp
    rw [ha]
    exact ⟨a*(2*z+1)^2,by ring⟩
  have right : 4*R∣2*(Y+1)+2*R := ⟨z+1,by rw [eq];ring⟩
  apply Nat.ModEq.add_right_cancel' (2*(Y+1))
  rw [show Y^2+2*(Y+1)=1+(Y+1)^2 by ring,
    show 1+2*R+2*(Y+1)=1+(2*(Y+1)+2*R) by ring]
  exact (Nat.add_modEq_left_iff.mpr a).trans (Nat.add_modEq_left_iff.mpr right).symm

theorem fox_swap {W : ℕ} (yo : Y%2=1) (wo : W%2=1) (dv : 2*R∣B)
    (adj : Y+W=B ∨ B+W=Y) : W^2 ≡ Y^2 [MOD 4*R] := by
  rcases adj with minus|plus
  · have eq : Y^2+B*W=W^2+B*Y := by rw [←minus];ring
    have same := (show W ≡ Y [MOD 2] by unfold Nat.ModEq;omega).mul_left' B
    have lift := same.of_dvd (show 4*R∣B*2 by
      rw [show 4*R=2*R*2 by ring];exact mul_dvd_mul dv (dvd_refl 2))
    exact (Nat.ModEq.add_right_cancel lift (by rw [eq] : Y^2+B*W ≡ W^2+B*Y [MOD 4*R])).symm
  have hit : 4*R∣B*(Y+W) := by
    rw [show 4*R=2*R*2 by ring]
    exact mul_dvd_mul dv (by omega)
  have line : Y^2=W^2+B*(Y+W) := by rw [←plus];ring
  rw [line]
  exact (Nat.add_modEq_left_iff.mpr hit).symm

#print axioms fox_order
#print axioms fox_square
#print axioms fox_swap

end FiveSeedForest
