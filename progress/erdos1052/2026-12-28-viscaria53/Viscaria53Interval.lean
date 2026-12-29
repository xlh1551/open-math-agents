import Violet53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n i j p : ℕ} {S : Finset ℕ} {m r v a c : ℚ}

def vsaDelta : ℚ := 1 + 1/2^55

theorem vsa_positive : 0 < vsaDelta ∧ 1 ≤ vsaDelta := by decide +kernel

/-- Keep the exact binary correction before bounding it by 2⁻⁵⁵. -/
theorem vsa_binary (D : Data n S) (shape : S = crlLabels 53)
    (vector : chvVector (sourceForest n S 2) 53 = tmxH50.1)
    (big : 55 ≤ padicValNat 2 n) :
    arnRatio (anchorForest n S) ≤ fmtRatio tmxH50.1 * vsaDelta := by
  let T := sourceForest n S 2
  let j := padicValNat 2 n+1-charge T 2
  let e := padicValNat 2 n
  let M := aubOdd S T
  let R := arnRatio (anchorForest n S)
  have pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 11^oddCost S T) (crs_limits D T).1
  have eq : R = csmRatio j M * (1+1/2^e) := by
    have frac : 1+(1:ℚ)/2^e = (2^e+1)/2^e := by
      rw [add_div, div_self (by positivity : (2:ℚ)^e ≠ 0)]
    change R = (2 * (2:ℚ)^j / (3*M)) * (1+1/2^e)
    rw [frac, div_mul_div_comm, eq_div_iff (by positivity)]
    calc
      _ = (3:ℚ) * M * R * 2^e := by ring
      _ = _ := chv_identity D
  rw [←vector, (mlw_index D shape).2.2]
  change R ≤ csmRatio j M * vsaDelta
  rw [eq]
  have le : (2:ℚ)^55 ≤ 2^e := pow_le_pow_right₀ (by norm_num) big
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) le))
    (by unfold csmRatio; positivity)

theorem vsa_power (large : 55 ≤ p) (floor : 2 < m * r)
    (balance : m * r * 2^j = 2^p+1) :
    2^(p-j) ≤ m*r ∧ m*r ≤ vsaDelta * 2^(p-j) := by
  obtain ⟨lt, low, _⟩ := urt_power (by omega : 31 ≤ p) floor balance
  have join : (2:ℚ)^(p-j) * 2^j = 2^p := by rw [←pow_add, Nat.sub_add_cancel lt.le]
  refine ⟨low, le_of_mul_le_mul_right ?_ (by positivity : (0:ℚ) < 2^j)⟩
  rw [balance, mul_assoc, join, vsaDelta]
  have le := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) large
  linarith only [le]

/-- Divide the full ratio interval by the restricted one. -/
theorem vsa_other (ap : 0 < a) (vp : 0 < v)
    (low : a ≤ r) (high : r ≤ a * vsaDelta) (first : c ≤ v*r)
    (last : v*r ≤ c * vsaDelta) :
    (c/a)/vsaDelta ≤ v ∧ v ≤ (c/a)*vsaDelta := by
  have dp := vsa_positive.1
  constructor
  · rw [div_le_iff₀ dp, div_le_iff₀ ap]
    calc
      _ ≤ v * (a * vsaDelta) := first.trans (mul_le_mul_of_nonneg_left high vp.le)
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ ap]
  exact (mul_le_mul_of_nonneg_left low vp.le).trans last

#print axioms vsa_positive
#print axioms vsa_binary
#print axioms vsa_power
#print axioms vsa_other

end FiveSeedForest
