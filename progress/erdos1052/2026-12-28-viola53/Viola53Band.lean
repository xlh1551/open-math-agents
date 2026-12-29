import Viola53Tables

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n j i t : ℕ} {S W X : Finset ℕ} {r : ℚ}

/-- The bare price on the selected set and the upper bound one on
the forest ratio identify a unique shift i. -/
theorem vla_shift (fits : vlaFits X j) (upper : r ≤ 1)
    (price : lotTail * urtP X ≤ llpRate 17 * r)
    (lo : 2^i ≤ vlaM X * r) (hi : vlaM X * r ≤ vlaBeta * 2^i) : i = j := by
  obtain ⟨mp, cap, floor⟩ := fits
  have bp : 0 < vlaBeta := by decide +kernel
  have rp := zero_le_one.trans (llp_rate 17)
  apply le_antisymm
  · by_contra! gt
    have step := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show j+1 ≤ i by omega)
    exact cap.not_ge (step.trans (lo.trans (mul_le_of_le_one_right mp.le upper)))
  by_contra! gt
  have step := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show i ≤ j-1 by omega)
  apply floor.not_ge
  calc
    _ ≤ vlaM X * (llpRate 17 * r) := mul_le_mul_of_nonneg_left price mp.le
    _ = vlaM X * r * llpRate 17 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left step bp.le)) rp

theorem vla_band (D : Data n S) (large : 17 ≤ padicValNat 2 n) (shape : S = crlLabels 53)
    (vector : chvVector (sourceForest n S 2) 53 = tmxH50.1)
    (sel : lotChosen n S = tulKeys true) (td : t ∣ padicValNat 2 n) (big : 31 ≤ t)
    (state : valState n S t = ({17},X)) (fits : vlaFits X j) :
    let K := arnForest n S t
    K ⊆ anchorForest n S ∧ chrClosed n S K ∧ chrClosed n S (anchorForest n S \ K) ∧
      ulmOne (lotChosen n S) K 17 ∧ K ∩ lotChosen n S = X ∧
      vlaT X j ≤ arnRatio K ∧ arnRatio K ≤ vlaBeta * vlaT X j := by
  intro K
  have mask : K ∩ lotChosen n S = X := congrArg Prod.snd state
  have labels : valZ (lotChosen n S) K = {17} := congrArg Prod.fst state
  obtain ⟨sub, closed, other, price, _, _, _, _, bal⟩ := tus_complete D shape td
  have one : ulmOne (lotChosen n S) K 17 := by
    intro s sm
    rw [val_unit (ulm_cap true vector sel) sub s sm, labels]
    simp only [mem_singleton]
  refine ⟨sub, closed, other, one, mask, ?_⟩
  have label : 17 ∈ crlLabels 53 := by decide
  have mass : 3 * (aubOdd S K : ℚ) = vlaM X := by
    rw [shape, urt_odd one label, mask]
    rfl
  have left := urt_price one label price
  rw [mask] at left
  have low : fmtRatio tmxH50.1 ≤ arnRatio (anchorForest n S) := by
    rw [←vector, (mlw_index D shape).2.2]
    exact (eut_binary D large).1
  have kr := (urt_ratios sub (urt_global.1.trans_le low)).1
  obtain ⟨_, lo, hi⟩ := urt_power big (urt_mass D kr) bal
  rw [mass] at lo hi
  have shift := vla_shift fits (arn_upper K) left lo hi
  rw [shift] at lo hi
  constructor
  · exact (div_le_iff₀ fits.1).mpr (by rwa [mul_comm] at lo)
  rw [vlaT, ←mul_div_assoc, le_div_iff₀ fits.1, mul_comm]
  exact hi

#print axioms vla_shift
#print axioms vla_band

end FiveSeedForest
