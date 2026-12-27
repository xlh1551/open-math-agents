import EyebrightData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (m : EybMode) {q p d r k : ℕ}

theorem eyb_floor (dp : 0 < d) (le : d ≤ r+1) : eybFloor d ≤ eybY m r := by
  have bound : (d:ℚ) ≤ r+1 := by exact_mod_cast le
  have hi := mul_le_mul_of_nonneg_left (eyb_unit m r).2 (by positivity : (0:ℚ) ≤ d)
  unfold eybFloor eybY
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [bound, hi]

/-- A single boost suffices for an unlisted child or a large multiplier,
regardless of other children. -/
theorem eyb_drop (hq : 1 < q) (hk : 2 ≤ k) (room : q*k ≤ r+1)
    (wide : q ∉ eybKeys m ∨ 2000 ≤ k) : eybRet m q ≤ eybY m r := by
  have qp : 0 < q := by omega
  have kp : 0 < k := by omega
  have pay : (2:ℚ) ≤ (k:ℚ) * eybC m q := by
    rcases wide with out|big
    · rw [eyb_default m out, mul_one]
      exact_mod_cast hk
    have lo : (2000:ℚ) ≤ k := by exact_mod_cast big
    have aux := mul_le_mul_of_nonneg_left (eyb_unit m q).1 (by positivity : (0:ℚ) ≤ k)
    linarith only [lo, aux]
  apply le_trans _ (eyb_floor m (Nat.mul_pos qp kp) room)
  unfold eybRet eybFloor
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left pay (by positivity : (0:ℚ) ≤ q)]

theorem eyb_pair_bound (hq : 1 < q) (lt : q < p)
    (edge : r+1 = 2*q*p ∨ 4*q*p ≤ r+1) : eybRet m q * eybRet m p ≤ eybY m r := by
  have hp := hq.trans lt
  have qp : 0 < q := by omega
  have pp : 0 < p := by omega
  have room : 2*q*p ≤ r+1 := by
    rcases edge with e|e
    · exact e.ge
    exact (Nat.mul_le_mul_right p (Nat.mul_le_mul_right q (by decide : 2 ≤ 4))).trans e
  by_cases wide : q ∉ eybKeys m ∨ 1000 ≤ p
  · apply le_trans (mul_le_of_le_one_right (eyb_ret m hq).1.le (eyb_ret m hp).2)
    exact eyb_drop m hq (k := 2*p) (by omega)
      (by rw [show q*(2*p) = 2*q*p by ring]; exact room) (wide.imp_right (fun h => by omega))
  push Not at wide
  by_cases pin : p ∈ eybKeys m
  · have qs : q ∈ eybSmall m :=
      List.mem_filter.mpr ⟨wide.1, decide_eq_true (lt.trans wide.2)⟩
    have ps : p ∈ eybSmall m :=
      List.mem_filter.mpr ⟨pin, decide_eq_true wide.2⟩
    have check := eyb_small m q qs p ps lt
    split at check
    · rename_i special
      rcases edge with e|e
      · have same : r = 6277 := by rw [special.1, special.2] at e; omega
        rw [same]
        exact check.1
      exact check.2.trans (eyb_floor m (by positivity) e)
    exact check.trans (eyb_floor m (by positivity) room)
  rw [mul_comm]
  apply le_trans (mul_le_of_le_one_right (eyb_ret m hp).1.le (eyb_ret m hq).2)
  exact eyb_drop m hp (k := 2*q) (by omega)
    (by rw [show p*(2*q) = 2*q*p by ring]; exact room) (Or.inl pin)

theorem eyb_pair {a : ℚ} (ha : 1 ≤ a) (hr : 1 < r) (hq : 1 < q) (lt : q < p)
    (edge : r+1 = 2*q*p ∨ 4*q*p ≤ r+1) :
    1 ≤ a * eybY m r * (eybBoost m q * eybBoost m p) := by
  have hp := hq.trans lt
  calc
    1 = eybRet m q * eybRet m p * (eybBoost m q * eybBoost m p) := by
      rw [mul_mul_mul_comm, eyb_inverse m hq, eyb_inverse m hp, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((eyb_pair_bound m hq lt edge).trans (le_mul_of_one_le_left (eyb_y_pos m hr).le ha))
      (mul_nonneg (zero_le_one.trans (eyb_boost m hq)) (zero_le_one.trans (eyb_boost m hp)))

#print axioms eyb_floor
#print axioms eyb_drop
#print axioms eyb_pair_bound
#print axioms eyb_pair

end FiveSeedForest
