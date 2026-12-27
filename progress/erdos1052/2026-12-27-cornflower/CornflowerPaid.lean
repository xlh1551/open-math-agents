import CornflowerBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

theorem cfy_test : ∀ q ∈ citList, q ≠ 7 ∧ 1 < q ∧ q+1 ≤ 8192 ∧ 2^citPower q ∣ q+1 ∧
    cfyScale q * 8191^citPower q * (q+1) + 8192^citPower q * cdrScale true q ≤
    8192^citPower q * (q*1000000) := by
  decide +kernel

theorem cfy_paid (D : Data n S) {q : ℕ} (h : q ∈ citZ S) : cfyB q ≤ cdrFactor true q := by
  obtain ⟨_, lo, hi, dv, hit⟩ := cfy_test q (List.mem_toFinset.mp (cit_list D h))
  have le : citPower q ≤ branchCost q := (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp dv
  have cast : (cfyScale q : ℚ) * 8191^citPower q * (q+1) +
      8192^citPower q * (cdrScale true q : ℚ) ≤ 8192^citPower q * ((q:ℚ)*1000000) := by
    exact_mod_cast hit
  rw [cdrFactor, cfyB, if_neg hi.not_gt]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (cdr_rate true) le) (cdr_y_pos true lo).le)
  rw [cdr_lambda, div_pow, cdrY, cdrC]
  field_simp
  linarith only [cast]

#print axioms cfy_test
#print axioms cfy_paid

end FiveSeedForest
