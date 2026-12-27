import ComfreyBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cmy_test : ∀ q ∈ citList, q ≠ 7 ∧ 1 < q ∧ q+1 ≤ 8192 ∧ 2^citPower q ∣ q+1 ∧
    cmyScale q * 5999^citPower q * (q+1) + 6000^citPower q * cmbScale true q ≤
    6000^citPower q * (q*1000000) := by
  decide +kernel

theorem cmy_paid (D : Data n S) {q : ℕ} (h : q ∈ citZ S) : cmyB q ≤ cmbFactor true q := by
  obtain ⟨_, lo, hi, dv, hit⟩ := cmy_test q (List.mem_toFinset.mp (cit_list D h))
  have le : citPower q ≤ branchCost q := (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp dv
  have cast : (cmyScale q : ℚ) * 5999^citPower q * (q+1) +
      6000^citPower q * (cmbScale true q : ℚ) ≤ 6000^citPower q * ((q:ℚ)*1000000) := by
    exact_mod_cast hit
  rw [cmbFactor, cmyB, if_neg hi.not_gt]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (cmb_rate true) le) (cmb_y_pos true lo).le)
  rw [cmb_lambda, div_pow, cmbY, cmbC]
  field_simp
  linarith only [cast]

#print axioms cmy_test
#print axioms cmy_paid

end FiveSeedForest
