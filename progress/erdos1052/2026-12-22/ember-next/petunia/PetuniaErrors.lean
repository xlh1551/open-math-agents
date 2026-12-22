import PetuniaDiff

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem pet_error (A R : ℕ) (odd : Odd a) (low : 4∣G)
    (ec : 16∣z*c) (ex : 16∣2*R*c) :
    A*(G^2*z^3+3*(z*c)) ≡ 0 [MOD 16] ∧
    A*(G*z^2*a^2+R+6*a*(z*c)+2*R*c) ≡ A*(G*z^2+R) [MOD 16] := by
  have sq : 16∣G^2 := pow_dvd_pow_of_dvd low 2
  refine ⟨Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_add
    (dvd_mul_of_dvd_left sq _) (dvd_mul_of_dvd_right ec _)) _),?_⟩
  apply Nat.ModEq.mul_left
  apply (Nat.add_modEq_left_iff.mpr ex).trans
  apply (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right ec (6*a))).trans
  apply Nat.ModEq.add_right
  have hit : a^2 ≡ 1 [MOD 4] := (show a^2 ≡ 1 [MOD 8] from oxal_sq odd).of_dvd (by decide)
  have dv : 16∣G*z^2*4 := mul_dvd_mul (dvd_mul_of_dvd_left low _) (dvd_refl 4)
  simpa only [mul_one] using (hit.mul_left' (G*z^2)).of_dvd dv

theorem pet_step_eq {J K : ℕ} (h : K ≡ J+B [MOD 16]) :
    K%16=oxalStep 0 (B%16) (J%16) ∧ K%16=oxalMid 0 (B%16) (J%16) := by
  unfold oxalStep oxalMid
  simp only [if_true]
  unfold Nat.ModEq at h
  omega

theorem pet_step_neg {J K : ℕ} (nz : C≠0) (h : K+J ≡ B [MOD 16]) :
    K%16=oxalStep C (B%16) (J%16) := by
  rw [oxalStep,if_neg nz]
  unfold Nat.ModEq at h
  omega

theorem pet_mid_neg {J K : ℕ} (nz : C≠0) (h : K+J+B ≡ 0 [MOD 16]) :
    K%16=oxalMid C (B%16) (J%16) := by
  rw [oxalMid,if_neg nz]
  unfold Nat.ModEq at h
  omega

#print axioms pet_error
#print axioms pet_step_eq
#print axioms pet_step_neg
#print axioms pet_mid_neg

end FiveSeedForest
