import ReedData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

/-- Uniform bounds for representatives after arbitrary shifts and one optional factor R. -/
def SedgeBox (U R N k : ℕ) (α : ℤ) (h : ℕ) : Prop :=
  ∀ i b : ℕ, b≤1 → ∃ z : ℤ,
    α*(R:ℤ)^b*(U:ℤ)^i ≡ z [ZMOD (U:ℤ)^k] ∧
    N^i*z.natAbs ≤ h*(N^(k-1)*R*U^(k-1))

theorem sedge_mono (H : SedgeBox U R N k α h) (le : h≤m) : SedgeBox U R N k α m := by
  intro i b hb
  obtain ⟨z,eq,sz⟩ := H i b hb
  exact ⟨z,eq,sz.trans (Nat.mul_le_mul_right _ le)⟩

theorem sedge_zero (dv : (U:ℤ)^k∣α) : SedgeBox U R N k α h := by
  intro i b _
  refine ⟨0,Int.modEq_zero_iff_dvd.mpr ?_,by simp⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _

theorem sedge_one (rp : 0<R) (np : 0<N) (up : 0<U) : SedgeBox U R N k 1 1 := by
  intro i b hb
  by_cases small : i<k
  · refine ⟨_,Int.ModEq.refl _,?_⟩
    rw [one_mul,one_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast,←mul_assoc]
    have r : R^b≤R := by simpa only [pow_one] using Nat.pow_le_pow_right rp hb
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right np (by omega)) r)
      (Nat.pow_le_pow_right up (by omega))
  refine ⟨0,Int.modEq_zero_iff_dvd.mpr ?_,by simp⟩
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (show k ≤ i by omega)) _

#print axioms sedge_mono
#print axioms sedge_zero
#print axioms sedge_one

end FiveSeedForest
