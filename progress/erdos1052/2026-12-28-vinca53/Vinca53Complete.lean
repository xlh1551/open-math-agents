import Vinca53Leaves

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n m : ℕ} {S W A : Finset ℕ} {l u P : ℚ}

theorem vnc_deficit (D : Data n S) (sub : W ⊆ ordinary n S)
    (room : vncRoom W A) (lo : 1 < m) (size : ∀ r ∈ W, m ≤ r) :
    1 - arnRatio W ≤ 2 * (A.card + 2 : ℚ) * arn_weight m := by
  have free := vnc_series lo (L := arn_terminals W \ vncPaid W)
    (fun r rm => size r (mem_filter.mp (mem_sdiff.mp rm).1).1) (vnc_free sub)
  have paid := vnc_paid room lo size
  have split := sum_sdiff (f := arn_weight)
    (show vncPaid W ⊆ arn_terminals W from filter_subset _ _)
  apply (arn_deficit_bound D sub).trans
  rw [←split]
  linarith only [free, paid]

/-- Given P times the remaining ratio in [l,u], trap the least
remaining vertex m between two linear constraints. When P > u
the second supplies a finite upper bound for a candidate search. -/
theorem vnc_complete (D : Data n S) (sub : W ⊆ ordinary n S)
    (room : vncRoom W A) (mm : m ∈ W) (size : ∀ r ∈ W, m ≤ r)
    (pn : 0 ≤ P) (low : l ≤ P * arnRatio W) (high : P * arnRatio W ≤ u) :
    l * (m+1) ≤ P*m ∧ (P-u) * (m-1) ≤ 2 * (A.card+2 : ℚ) * P := by
  have lo := (Nat.prime_of_mem_primeFactors (mem_filter.mp (sub mm)).1).one_lt
  have mp : (1:ℚ) < m := by exact_mod_cast lo
  constructor
  · have h := low.trans (mul_le_mul_of_nonneg_left (arn_single mm) pn)
    rw [←mul_div_assoc] at h
    exact (le_div_iff₀ (by positivity)).mp h
  have d := mul_le_mul_of_nonneg_left (vnc_deficit D sub room lo size) pn
  have le : P-u ≤ 2 * (A.card+2 : ℚ) * P * arn_weight m := by
    linarith only [high, d]
  rw [arn_weight, ←mul_div_assoc, mul_one] at le
  exact (le_div_iff₀ (sub_pos.mpr mp)).mp le

#print axioms vnc_deficit
#print axioms vnc_complete

end FiveSeedForest
