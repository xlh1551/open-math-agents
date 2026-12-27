import CitrusPrices

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S : Finset ℕ} {a : Bool}

theorem clk_nonneg (D : Data n S) (h : q ∈ cedPaid n S) : 0 ≤ clkA q :=
  le_min zero_le_one (div_nonneg (chr_y_pos false (cis_left D h).1.one_lt).le (cit_unit q).1.le)

theorem clk_one (q : ℕ) : clkA q ≤ 1 := min_le_left _ _

theorem clk_binary (q : ℕ) : citB q * clkA q ≤ chrY false q := by
  rw [mul_comm]
  exact (le_div_iff₀ (cit_unit q).1).mp (min_le_right _ _)

theorem clk_outside (D : Data n S) (ha : a = true ↔ ¬4 ∣ n.factorization 11)
    (h : q ∈ cisPaid n S a) : citB q ≤ cinFactor q := by
  have eligible := cis_right D ha h
  rcases cit_hit D eligible with mem|high
  · exact cit_paid D mem
  rw [cit_default high, cinFactor, if_neg (by omega : q ≠ 7)]
  exact chr_tail eligible.2.1 high.le

theorem clk_entry (D : Data n S) (sm : s ∈ S) (h : q ∈ cedPaid n S)
    (dv : s ∣ q+1) :
    (if q = clkWitness s then clkFirst s else clkLater s) ≤ clkA q := by
  obtain ⟨_, first, tail⟩ := clk_table D sm
  have bound : (if q = clkWitness s then clkFirst s else clkLater s) ≤ 1-2*((1:ℚ)/8192) := by
    split_ifs
    · exact first.trans tail
    exact tail
  refine le_min (bound.trans (by norm_num)) ((le_div_iff₀ (cit_unit q).1).mpr ?_)
  rcases cit_hit D (cis_left D h) with mem|high
  · exact clk_check D sm q (List.mem_toFinset.mp (cit_list D mem)) dv
  rw [cit_default high, mul_one]
  have le : (8192:ℚ) ≤ q+1 := by exact_mod_cast high.le
  apply bound.trans
  apply le_trans _ (chr_loss false q)
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8192) le]

theorem clk_later (D : Data n S) (sm : s ∈ S) (h : q ∈ cedPaid n S)
    (dv : s ∣ q+1) (ne : q ≠ clkWitness s) : clkLater s ≤ clkA q := by
  simpa only [if_neg ne] using clk_entry D sm h dv

theorem clk_first (D : Data n S) (sm : s ∈ S) (h : clkWitness s ∈ cedPaid n S)
    (dv : s ∣ clkWitness s+1) : clkFirst s ≤ clkA (clkWitness s) := by
  have le := clk_entry D sm h dv
  rw [if_pos (rfl : clkWitness s = clkWitness s)] at le
  exact le

#print axioms clk_nonneg
#print axioms clk_one
#print axioms clk_binary
#print axioms clk_outside
#print axioms clk_entry
#print axioms clk_later
#print axioms clk_first

end FiveSeedForest
