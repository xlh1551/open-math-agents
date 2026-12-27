import CelosiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n s i j : ℕ} {S : Finset ℕ}

-- For a fixed label s, at most one leaf can attain the first value
-- of q+1. The second bound holds for every other leaf.
def ctrBase (s : ℕ) : ℕ := if s%3 = 1 then 2*s-1 else 4*s-1

def ctrFirst : ℕ → ℚ
  | 11 => 171/176
  | 17 => 267/272
  | 19 => 291/304
  | 41 => 162/164
  | 53 => 210/212
  | 79 => 1251/1264
  | _ => 1

def ctrLater : ℕ → ℚ
  | 11 => 174/176
  | 17 => 270/272
  | 19 => 150/152
  | 41 => 162/164
  | 53 => 210/212
  | 79 => 630/632
  | _ => 1

def ctrFactor (s : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => ctrFirst s * ctrLater s ^ k

theorem ctr_cases (D : Data n S) (sm : s ∈ S) :
    s = 11 ∨ s = 17 ∨ s = 19 ∨ s = 41 ∨ s = 53 ∨ s = 79 := by
  rcases D.shape with e|e <;> rw [e] at sm <;>
    simp only [mem_insert, mem_singleton] at sm <;> tauto

theorem ctr_table (D : Data n S) (sm : s ∈ S) :
    0 < ctrFirst s ∧ ctrFirst s ≤ ctrLater s ∧ ctrLater s ≤ 1 ∧
      ctrFirst s = cedY (ctrBase s) := by
  rcases ctr_cases D sm with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [ctrFirst, ctrLater, ctrBase, cedY, cedC, cedScale, cedNext, cedShort]

theorem ctr_pos (D : Data n S) (sm : s ∈ S) (i : ℕ) : 0 < ctrFactor s i := by
  obtain ⟨a, ab, _, _⟩ := ctr_table D sm
  cases i with
  | zero => exact zero_lt_one
  | succ i => exact mul_pos a (pow_pos (a.trans_le ab) _)

theorem ctr_anti (D : Data n S) (sm : s ∈ S) (le : i ≤ j) :
    ctrFactor s j ≤ ctrFactor s i := by
  obtain ⟨a, ab, b, _⟩ := ctr_table D sm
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

#print axioms ctr_cases
#print axioms ctr_table
#print axioms ctr_pos
#print axioms ctr_anti

end FiveSeedForest
