import CitrusBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

def citPower (q : ℕ) : ℕ :=
  if 64 ∣ q+1 then 6 else if 32 ∣ q+1 then 5 else if 16 ∣ q+1 then 4
  else if 8 ∣ q+1 then 3 else if 4 ∣ q+1 then 2 else 1

theorem cit_test : ∀ q ∈ citList, q ≠ 7 ∧ 1 < q ∧ q+1 ≤ 8192 ∧ 2^citPower q ∣ q+1 ∧
    citScale q * 1250^citPower q * (q+1) + 1251^citPower q * chrScale true q ≤
    1251^citPower q * (q*1000000) := by
  decide +kernel

theorem cit_paid (D : Data n S) {q : ℕ} (h : q ∈ citZ S) : citB q ≤ cinFactor q := by
  obtain ⟨ne, lo, hi, dv, hit⟩ := cit_test q (List.mem_toFinset.mp (cit_list D h))
  have le : citPower q ≤ branchCost q := (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp dv
  have cast : (citScale q : ℚ) * 1250^citPower q * (q+1) +
      1251^citPower q * (chrScale true q : ℚ) ≤ 1251^citPower q * ((q:ℚ)*1000000) := by
    exact_mod_cast hit
  rw [cinFactor, if_neg ne, chrFactor, citB, if_neg hi.not_gt]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (chr_rate true) le) (chr_y_pos true lo).le)
  rw [chr_lambda, div_pow, chrY, chrC]
  field_simp
  linarith only [cast]

#print axioms cit_test
#print axioms cit_paid

end FiveSeedForest
