import ComfreyPrices

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S : Finset ℕ} {a : Bool}

theorem cmz_nonneg (D : Data n S) (h : q ∈ cedPaid n S) : 0 ≤ cmzA q :=
  le_min zero_le_one (div_nonneg (cmb_y_pos false (cis_left D h).1.one_lt).le (cmy_unit q).1.le)

theorem cmz_one (q : ℕ) : cmzA q ≤ 1 := min_le_left _ _

theorem cmz_binary (q : ℕ) : cmyB q * cmzA q ≤ cmbY false q := by
  rw [mul_comm]
  exact (le_div_iff₀ (cmy_unit q).1).mp (min_le_right _ _)

theorem cmz_outside (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (h : q ∈ cmfPaid n S a) : cmyB q ≤ cmbFactor true q := by
  have eligible := cmf_right D ha h
  rcases cit_hit D eligible with mem|high
  · exact cmy_paid D mem
  rw [cmy_default high]
  exact cmb_tail eligible.2.1 high.le

theorem cmz_entry (D : Data n S) (sm : s ∈ S) (h : q ∈ cedPaid n S)
    (dv : s ∣ q+1) :
    (if q = cmzWitness s then cmzFirst s else cmzLater s) ≤ cmzA q := by
  obtain ⟨_, first, tail⟩ := cmz_table D sm
  have bound : (if q = cmzWitness s then cmzFirst s else cmzLater s) ≤ 1-2*((1:ℚ)/8192) := by
    split_ifs
    · exact first.trans tail
    exact tail
  refine le_min (bound.trans (by norm_num)) ((le_div_iff₀ (cmy_unit q).1).mpr ?_)
  rcases cit_hit D (cis_left D h) with mem|high
  · exact cmz_check D sm q (List.mem_toFinset.mp (cit_list D mem)) dv
  rw [cmy_default high, mul_one]
  have le : (8192:ℚ) ≤ q+1 := by exact_mod_cast high.le
  apply bound.trans
  apply le_trans _ (cmb_loss false q)
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8192) le]

theorem cmz_later (D : Data n S) (sm : s ∈ S) (h : q ∈ cedPaid n S)
    (dv : s ∣ q+1) (ne : q ≠ cmzWitness s) : cmzLater s ≤ cmzA q := by
  simpa only [if_neg ne] using cmz_entry D sm h dv

theorem cmz_first (D : Data n S) (sm : s ∈ S) (h : cmzWitness s ∈ cedPaid n S)
    (dv : s ∣ cmzWitness s+1) : cmzFirst s ≤ cmzA (cmzWitness s) := by
  have le := cmz_entry D sm h dv
  rw [if_pos (rfl : cmzWitness s = cmzWitness s)] at le
  exact le

#print axioms cmz_nonneg
#print axioms cmz_one
#print axioms cmz_binary
#print axioms cmz_outside
#print axioms cmz_entry
#print axioms cmz_later
#print axioms cmz_first

end FiveSeedForest
