import SedgeWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_sign {σ : ℤ} (sgn : σ.natAbs=1) (room : q≤R) :
    R≤(2*σ*R-q).natAbs ∧ (2*σ*R-q).natAbs≤3*R := by
  have high := Int.natAbs_add_le (2*σ*R) (-(q:ℤ))
  have low := Int.natAbs_add_le (2*σ*R-q) (q:ℤ)
  rw [sub_add_cancel] at low
  have eq : (2*σ*R).natAbs=2*R := by
    rw [Int.natAbs_mul,Int.natAbs_mul,sgn,Int.natAbs_natCast,mul_one];rfl
  rw [←sub_eq_add_neg,eq,Int.natAbs_neg,Int.natAbs_natCast] at high
  rw [eq,Int.natAbs_natCast] at low
  omega

theorem sedge_residue {x : ℤ} (dv : ((T+1:ℕ):ℤ)∣x+q+2*R*(T:ℤ)^n) :
    ((T+1:ℕ):ℤ)∣x+q+2*R*(-1:ℤ)^n := by
  have base : (T:ℤ) ≡ -1 [ZMOD ((T+1:ℕ):ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    push_cast
    exact dvd_refl _
  have h := ((base.pow n).mul_left (2*R)).add_left (x+q)
  exact Int.modEq_zero_iff_dvd.mp (h.symm.trans (Int.modEq_zero_iff_dvd.mpr dv))

theorem sedge_div {σ x : ℤ} (sg : σ^2=1) (sq : R^2=B*T)
    (dv : ((T+1:ℕ):ℤ)∣x+q+2*R*σ) :
    ((T+1:ℕ):ℤ)∣(2*σ*R-q)*x-((q^2+4*B:ℕ):ℤ) := by
  have fit : (R:ℤ)^2=(B:ℤ)*T := by exact_mod_cast sq
  have eq : (2*σ*R-q)*x-((q^2+4*B:ℕ):ℤ) =
      (2*σ*R-q)*(x+q+2*R*σ)-4*B*((T+1:ℕ):ℤ) := by
    push_cast
    nlinarith only [fit,congrArg (· * (R:ℤ)^2) sg]
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_right dv _) (dvd_mul_left _ _)

#print axioms sedge_sign
#print axioms sedge_residue
#print axioms sedge_div

end FiveSeedForest
