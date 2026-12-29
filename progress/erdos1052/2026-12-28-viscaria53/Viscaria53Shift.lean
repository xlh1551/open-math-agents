import Viscaria53Interval

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n p i : ℕ} {S : Finset ℕ} {x : ValState} {r : ℚ}

def vsaMass (x : ValState) : ℕ :=
  3 * ((∏ s ∈ x.1, s) * aubOdd (crlLabels 53) x.2)

def vsaJ (x : ValState) : ℕ := Nat.log2 (vsaMass x)

def vsaT (x : ValState) : ℚ := 2^vsaJ x / vsaMass x

def vsaFits (x : ValState) : Prop :=
  0 < (vsaMass x : ℚ) ∧ (vsaMass x : ℚ) < 2^(vsaJ x+1) ∧
    vsaDelta * 2^(vsaJ x-1) < (vsaMass x : ℚ) * (2/3)

theorem vsa_shift (fits : vsaFits x) (rl : 2/3 < r) (rh : r ≤ 1)
    (low : 2^i ≤ (vsaMass x:ℚ)*r) (high : (vsaMass x:ℚ)*r ≤ vsaDelta*2^i) :
    i = vsaJ x := by
  obtain ⟨mp, cap, floor⟩ := fits
  apply le_antisymm
  · by_contra! gt
    have step := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show vsaJ x+1 ≤ i by omega)
    exact cap.not_ge (step.trans (low.trans (mul_le_of_le_one_right mp.le rh)))
  by_contra! gt
  have step := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show i ≤ vsaJ x-1 by omega)
  exact floor.not_ge ((mul_le_mul_of_nonneg_left rl.le mp.le).trans
    (high.trans (mul_le_mul_of_nonneg_left step vsa_positive.1.le)))

theorem vsa_center (fits : vsaFits x) (rl : 2/3 < r) (rh : r ≤ 1)
    (low : 2^i ≤ (vsaMass x:ℚ)*r) (high : (vsaMass x:ℚ)*r ≤ vsaDelta*2^i) :
    0 < vsaT x ∧ vsaT x ≤ r ∧ r ≤ vsaT x * vsaDelta := by
  have mp := fits.1
  have same := vsa_shift fits rl rh low high
  rw [same, mul_comm (vsaMass x:ℚ)] at low high
  unfold vsaT
  refine ⟨div_pos (by positivity) mp, (div_le_iff₀ mp).mpr low, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ mp, mul_comm _ vsaDelta]
  exact high

#print axioms vsa_shift
#print axioms vsa_center

end FiveSeedForest
