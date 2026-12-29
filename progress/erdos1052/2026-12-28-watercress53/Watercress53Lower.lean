import Wallflower53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {s a b m : ℕ}

/-- The numerator and denominator of the tolerance are s+1 and s. -/
def wcrScale : ℕ := 2^55

theorem wcr_scale : 0 < wcrScale ∧
    vsaDelta = (wcrScale+1:ℚ) / wcrScale := by decide +kernel

def wcrLo (s a b : ℕ) : ℕ := (s*b-1) / (a*(s+1)-s*b) + 1

theorem wcr_lower (sp : 0 < s) (bp : 0 < b)
    (gap : (s+1)*b < a*s)
    (le : 1 / ((s+1:ℚ)/s) * (m+1) ≤ (a:ℚ)/b * m) :
    wcrLo s a b ≤ m := by
  have step : s*b < a*(s+1) := by
    rw [add_mul, one_mul] at gap
    rw [mul_add, mul_one]
    omega
  have prodpos := Nat.mul_pos sp bp
  rw [wcrLo, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt step),
    Nat.mul_sub]
  rw [one_div_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)] at le
  have h : s*(m+1)*b ≤ a*m*(s+1) := by exact_mod_cast le
  have eq : s*(m+1)*b = m*(s*b)+s*b := by ring
  have eq' : a*m*(s+1) = m*(a*(s+1)) := by ring
  omega

theorem wcr_gap (sp : 0 < s) (bp : 0 < b) (gap : (s+1)*b < a*s) :
    (s+1:ℚ)/s < (a:ℚ)/b := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast gap

#print axioms wcr_scale
#print axioms wcr_lower
#print axioms wcr_gap

end FiveSeedForest
