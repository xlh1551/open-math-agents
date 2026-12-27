import ComfreyPaid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s q i j : ℕ} {S : Finset ℕ}

/-- Portion of the loss at a terminal that must still be charged when it
lies on the binary side. The common factor cmyB is accounted for once. -/
def cmzA (q : ℕ) : ℚ := min 1 (cmbY false q / cmyB q)

-- One distinguished possible value of q per label, then a uniform bound
-- for all other terminals with that label. They are ordered by factor.
def cmzFirst : ℕ → ℚ
  | 11 => 999315/1000000
  | 17 => 998926/1000000
  | 19 => 998973/1000000
  | 41 => 999132/1000000
  | 53 => 999443/1000000
  | 79 => 999205/1000000
  | _ => 1

def cmzLater : ℕ → ℚ
  | 11 => 999393/1000000
  | 17 => 999063/1000000
  | 19 => 999193/1000000
  | 41 => 999576/1000000
  | 53 => 999548/1000000
  | 79 => 999457/1000000
  | _ => 1

def cmzWitness : ℕ → ℕ
  | 11 => 967
  | 17 => 271
  | 19 => 607
  | 41 => 163
  | 53 => 211
  | 79 => 157
  | _ => 0

def cmzFactor (s : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => cmzFirst s * cmzLater s ^ k

theorem cmz_table (D : Data n S) (sm : s ∈ S) :
    0 < cmzFirst s ∧ cmzFirst s ≤ cmzLater s ∧ cmzLater s ≤ 1-2*((1:ℚ)/8192) := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [cmzFirst, cmzLater]

theorem cmz_pos (D : Data n S) (sm : s ∈ S) (i : ℕ) : 0 < cmzFactor s i := by
  obtain ⟨a, ab, _⟩ := cmz_table D sm
  cases i with
  | zero => exact zero_lt_one
  | succ i => exact mul_pos a (pow_pos (a.trans_le ab) _)

theorem cmz_anti (D : Data n S) (sm : s ∈ S) (le : i ≤ j) :
    cmzFactor s j ≤ cmzFactor s i := by
  obtain ⟨a, ab, upper⟩ := cmz_table D sm
  have b : cmzLater s ≤ 1 := upper.trans (by norm_num)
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

abbrev cmzTest (s q : ℕ) : Prop :=
  s ∣ q+1 → (if q = cmzWitness s then cmzFirst s else cmzLater s) * cmyB q ≤ cmbY false q

set_option maxHeartbeats 24000000 in
theorem cmz_check (D : Data n S) (sm : s ∈ S) : ∀ q ∈ citList, cmzTest s q := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms cmz_table
#print axioms cmz_pos
#print axioms cmz_anti
#print axioms cmz_check

end FiveSeedForest
