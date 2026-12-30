import Wormwood53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {m k : ℕ} {W : Finset ℕ} {P u : ℚ}

/-- A bound by the number of remaining vertices. This also applies
to sets of integers with no prescribed ordinary forest structure. -/
theorem xnt_deficit (large : 1 < m) (least : ∀ q ∈ W, m ≤ q) (cap : W.card ≤ k) :
    1 - arnRatio W ≤ k * arn_weight m := by
  apply (arn_deficit W (fun q qm => large.trans_le (least q qm))).trans
  calc
    _ ≤ ∑ _ ∈ W, arn_weight m := sum_le_sum fun q qm => vnc_mono large (least q qm)
    _ = W.card * arn_weight m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (vnc_nonneg large)

theorem xnt_bound (large : 1 < m) (least : ∀ q ∈ W, m ≤ q) (cap : W.card ≤ k)
    (pn : 0 ≤ P) (high : P * arnRatio W ≤ u) :
    (P-u) * (m-1) ≤ k * P := by
  have mp : (1:ℚ) < m := by exact_mod_cast large
  have d := mul_le_mul_of_nonneg_left (xnt_deficit large least cap) pn
  have le : P-u ≤ k * P * arn_weight m := by linarith only [high, d]
  rw [arn_weight, ←mul_div_assoc, mul_one] at le
  exact (le_div_iff₀ (sub_pos.mpr mp)).mp le

#print axioms xnt_deficit
#print axioms xnt_bound

end FiveSeedForest
