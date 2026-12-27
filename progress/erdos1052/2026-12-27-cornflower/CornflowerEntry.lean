import CornflowerPrices

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S : Finset ℕ} {a : Bool}

theorem cfz_nonneg (D : Data n S) (h : q ∈ cedPaid n S) : 0 ≤ cfzA q :=
  le_min zero_le_one (div_nonneg (cdr_y_pos false (cis_left D h).1.one_lt).le (cfy_unit q).1.le)

theorem cfz_one (q : ℕ) : cfzA q ≤ 1 := min_le_left _ _

theorem cfz_binary (q : ℕ) : cfyB q * cfzA q ≤ cdrY false q := by
  rw [mul_comm]
  exact (le_div_iff₀ (cfy_unit q).1).mp (min_le_right _ _)

theorem cfz_outside (D : Data n S) (ha : a = true ↔ n.factorization 11 = 2)
    (h : q ∈ cflPaid n S a) : cfyB q ≤ cdrFactor true q := by
  have eligible := cfl_right D ha h
  rcases cit_hit D eligible with mem|high
  · exact cfy_paid D mem
  rw [cfy_default high]
  exact cdr_tail eligible.2.1 high

theorem cfz_entry (D : Data n S) (sm : s ∈ S) (h : q ∈ cedPaid n S)
    (dv : s ∣ q+1) :
    cftPrice (cfzLater s) (cfzTiers s) q ≤ cfzA q := by
  have bound := (cft_le (cfz_table D sm) q).trans (cfz_tail D sm)
  refine le_min (bound.trans (by norm_num)) ((le_div_iff₀ (cfy_unit q).1).mpr ?_)
  rcases cit_hit D (cis_left D h) with mem|high
  · exact cfz_check D sm q (List.mem_toFinset.mp (cit_list D mem)) dv
  rw [cfy_default high, mul_one]
  have le : (8192:ℚ) ≤ q+1 := by exact_mod_cast high.le
  apply bound.trans
  apply le_trans _ (cdr_loss false q)
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8192) le]

#print axioms cfz_nonneg
#print axioms cfz_one
#print axioms cfz_binary
#print axioms cfz_outside
#print axioms cfz_entry

end FiveSeedForest
