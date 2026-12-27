import CitrusPaid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q i j : ℕ} {S : Finset ℕ}

/-- Portion of the loss at a terminal that must still be charged when it
lies on the binary side. The common factor citB is accounted for once. -/
def clkA (q : ℕ) : ℚ := min 1 (chrY false q / citB q)

-- One distinguished possible value of q per label, then a uniform bound
-- for all other terminals with that label. They are ordered by factor.
def clkWitness : ℕ → ℕ
  | 11 => 43
  | 17 => 271
  | 19 => 151
  | 41 => 163
  | 53 => 211
  | 79 => 157
  | _ => 0

def clkFirst : ℕ → ℚ
  | 11 => 997603/1000000
  | 17 => 995767/1000000
  | 19 => 997256/1000000
  | 41 => 997596/1000000
  | 53 => 997479/1000000
  | 79 => 997941/1000000
  | _ => 1

def clkLater : ℕ → ℚ
  | 11 => 998423/1000000
  | 17 => 997617/1000000
  | 19 => 997489/1000000
  | 41 => 999576/1000000
  | 53 => 999339/1000000
  | 79 => 998334/1000000
  | _ => 1

def clkFactor (s : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => clkFirst s * clkLater s ^ k

theorem clk_table (D : Data n S) (sm : s ∈ S) :
    0 < clkFirst s ∧ clkFirst s ≤ clkLater s ∧ clkLater s ≤ 1-2*((1:ℚ)/8192) := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [clkFirst, clkLater]

theorem clk_pos (D : Data n S) (sm : s ∈ S) (i : ℕ) : 0 < clkFactor s i := by
  obtain ⟨a, ab, _⟩ := clk_table D sm
  cases i with
  | zero => exact zero_lt_one
  | succ i => exact mul_pos a (pow_pos (a.trans_le ab) _)

theorem clk_anti (D : Data n S) (sm : s ∈ S) (le : i ≤ j) :
    clkFactor s j ≤ clkFactor s i := by
  obtain ⟨a, ab, upper⟩ := clk_table D sm
  have b : clkLater s ≤ 1 := upper.trans (by norm_num)
  have nn := (a.trans_le ab).le
  cases j with
  | zero =>
    rw [show i = 0 by omega]
  | succ j =>
    cases i with
    | zero =>
      exact (mul_le_of_le_one_right a.le (pow_le_one₀ nn b)).trans (ab.trans b)
    | succ i =>
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one nn b (Nat.le_of_succ_le_succ le)) a.le

abbrev clkTest (s q : ℕ) : Prop :=
  s ∣ q+1 → (if q = clkWitness s then clkFirst s else clkLater s) * citB q ≤ chrY false q

set_option maxHeartbeats 24000000 in
theorem clk_check (D : Data n S) (sm : s ∈ S) : ∀ q ∈ citList, clkTest s q := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms clk_table
#print axioms clk_pos
#print axioms clk_anti
#print axioms clk_check

end FiveSeedForest
