import Urtica53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {r v R T m P Q B : ℚ} {j t : ℕ}

/-- The price for the complement yields a lower bound on the price
of the selected keys of the restricted forest. -/
theorem urt_lower (rp : 0 < R) (tp : 0 < T) (vp : 0 < v) (pn : 0 ≤ P)
    (full : v * r ≤ B)
    (coeff : 999919/1000000 * R * T * B ≤ lotTail * (Q * P))
    (other : lotTail * Q ≤ T * v) : 999919/1000000 * R * r ≤ P := by
  apply le_of_mul_le_mul_right _ (mul_pos tp vp)
  calc
    _ = 999919/1000000 * R * T * (v * r) := by ring
    _ ≤ 999919/1000000 * R * T * B := mul_le_mul_of_nonneg_left full (by positivity)
    _ ≤ lotTail * (Q * P) := coeff
    _ = lotTail * Q * P := by ring
    _ ≤ T * v * P := mul_le_mul_of_nonneg_right other pn
    _ = _ := mul_comm _ _

/-- Remove the binary charge j. The restricted seed contributes a
relative error of at most 2⁻³¹. -/
theorem urt_power (large : 31 ≤ t) (floor : 2 < m * r)
    (balance : m * r * 2^j = 2^t+1) :
    j < t ∧ 2^(t-j) ≤ m * r ∧ m * r ≤ 1000011/1000000 * lotTail * 2^(t-j) := by
  have pt : (1:ℚ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have pj : (0:ℚ) < 2^j := by positivity
  have lt : j < t := by
    by_contra! le
    have cmp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) le
    linarith only [pt, cmp, balance, mul_lt_mul_of_pos_right floor pj]
  have join : (2:ℚ)^(t-j) * 2^j = 2^t := by rw [←pow_add, Nat.sub_add_cancel lt.le]
  refine ⟨lt, le_of_mul_le_mul_right ?_ pj, le_of_mul_le_mul_right ?_ pj⟩
  · rw [join, balance]
    exact le_add_of_nonneg_right zero_le_one
  rw [balance, mul_assoc, join]
  have le := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) large
  apply le_trans _ (mul_le_mul_of_nonneg_right urt_global.2 (by positivity : (0:ℚ) ≤ 2^t))
  linarith only [le]

theorem urt_near (large : 31 ≤ t) (mp : 0 ≤ m) (rp : 0 < R)
    (floor : 2 < m * r) (balance : m * r * 2^j = 2^t+1)
    (first : lotTail * P ≤ R * r) (second : 999919/1000000 * R * r ≤ P) :
    j < t ∧ urtNear (m * P / R) := by
  obtain ⟨lt, low, high⟩ := urt_power large floor balance
  refine ⟨lt, t-j, (le_div_iff₀ rp).mpr ?_, (div_le_iff₀ rp).mpr ?_⟩
  · calc
      _ = 999919/1000000 * R * 2^(t-j) := by ring
      _ ≤ 999919/1000000 * R * (m * r) := mul_le_mul_of_nonneg_left low (by positivity)
      _ = m * (999919/1000000 * R * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left second mp
  apply le_of_mul_le_mul_left _ lot_tail_pos
  calc
    _ = m * (lotTail * P) := by ring
    _ ≤ m * (R * r) := mul_le_mul_of_nonneg_left first mp
    _ = m * r * R := by ring
    _ ≤ 1000011/1000000 * lotTail * 2^(t-j) * R := mul_le_mul_of_nonneg_right high rp.le
    _ = _ := by ring

#print axioms urt_lower
#print axioms urt_power
#print axioms urt_near

end FiveSeedForest
