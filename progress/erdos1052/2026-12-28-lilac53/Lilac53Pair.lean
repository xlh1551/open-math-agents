import Lilac53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {q p d r k : ℕ}

theorem llb_floor (dp : 0 < d) (le : d ≤ r+1) : llbFloor d ≤ llbY r := by
  have bound : (d:ℚ) ≤ r+1 := by exact_mod_cast le
  have hi := mul_le_mul_of_nonneg_left (llb_unit r).2 (by positivity : (0:ℚ) ≤ d)
  unfold llbFloor llbY
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [bound, hi]

/-- A single boost suffices for an unlisted child or a large multiplier,
regardless of other children. -/
theorem llb_drop (hq : 1 < q) (hk : 2 ≤ k) (room : q*k ≤ r+1)
    (wide : q ∉ llbKeys ∨ 2000 ≤ k) : llbRet q ≤ llbY r := by
  have qp : 0 < q := by omega
  have kp : 0 < k := by omega
  have pay : (2:ℚ) ≤ (k:ℚ) * llbC q := by
    rcases wide with out|big
    · rw [llb_default out, mul_one]
      exact_mod_cast hk
    have lo : (2000:ℚ) ≤ k := by exact_mod_cast big
    have aux := mul_le_mul_of_nonneg_left (llb_unit q).1 (by positivity : (0:ℚ) ≤ k)
    linarith only [lo, aux]
  apply le_trans _ (llb_floor (Nat.mul_pos qp kp) room)
  unfold llbRet llbFloor
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left pay (by positivity : (0:ℚ) ≤ q)]

theorem llb_pair_bound (hq : 1 < q) (lt : q < p)
    (edge : r+1 = 2*q*p ∨ 4*q*p ≤ r+1) : llbRet q * llbRet p ≤ llbY r := by
  have hp := hq.trans lt
  have qp : 0 < q := by omega
  have pp : 0 < p := by omega
  have room : 2*q*p ≤ r+1 := by
    rcases edge with e|e
    · exact e.ge
    exact (Nat.mul_le_mul_right p (Nat.mul_le_mul_right q (by decide : 2 ≤ 4))).trans e
  by_cases wide : q ∉ llbKeys ∨ 1000 ≤ p
  · apply le_trans (mul_le_of_le_one_right (llb_ret hq).1.le (llb_ret hp).2)
    exact llb_drop hq (k := 2*p) (by omega)
      (by rw [show q*(2*p) = 2*q*p by ring]; exact room) (wide.imp_right (fun h => by omega))
  push Not at wide
  by_cases pin : p ∈ llbKeys
  · have qs : q ∈ llbSmall :=
      List.mem_filter.mpr ⟨wide.1, decide_eq_true (lt.trans wide.2)⟩
    have ps : p ∈ llbSmall :=
      List.mem_filter.mpr ⟨pin, decide_eq_true wide.2⟩
    have check := llb_small q qs p ps lt
    split at check
    · rename_i special
      rcases edge with e|e
      · have same : r = 6277 := by rw [special.1, special.2] at e; omega
        rw [same]
        exact check.1
      exact check.2.trans (llb_floor (by positivity) e)
    exact check.trans (llb_floor (by positivity) room)
  rw [mul_comm]
  apply le_trans (mul_le_of_le_one_right (llb_ret hp).1.le (llb_ret hq).2)
  exact llb_drop hp (k := 2*q) (by omega)
    (by rw [show p*(2*q) = 2*q*p by ring]; exact room) (Or.inl pin)

theorem llb_pair {a : ℚ} (ha : 1 ≤ a) (hr : 1 < r) (hq : 1 < q) (lt : q < p)
    (edge : r+1 = 2*q*p ∨ 4*q*p ≤ r+1) :
    1 ≤ a * llbY r * (llbBoost q * llbBoost p) := by
  have hp := hq.trans lt
  calc
    1 = llbRet q * llbRet p * (llbBoost q * llbBoost p) := by
      rw [mul_mul_mul_comm, llb_inverse hq, llb_inverse hp, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((llb_pair_bound hq lt edge).trans (le_mul_of_one_le_left (llb_y_pos hr).le ha))
      (mul_nonneg (zero_le_one.trans (llb_boost hq)) (zero_le_one.trans (llb_boost hp)))

#print axioms llb_floor
#print axioms llb_drop
#print axioms llb_pair_bound
#print axioms llb_pair

end FiveSeedForest
