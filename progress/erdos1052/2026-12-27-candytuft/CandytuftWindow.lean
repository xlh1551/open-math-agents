import CandytuftFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000




theorem cdy_interval {v R : ℚ} (vp : 0 < v) (small : 32*v ≤ 1)
    (rp : 0 < R) (up : R ≤ 1 + 4*v^3) (down : R⁻¹ ≤ 1 + 4*v^3) :
    (1 < (1+v)*R ∧ (1+v)*R ≤ 1+2*v) ∧
    (1-v < (1+v)⁻¹*R ∧ (1+v)⁻¹*R < 1-16/21*v) := by
  have p : 0 < 1+v := by positivity
  have cap : 0 < 1+4*v^3 := by positivity
  have low := (inv_le_iff_one_le_mul₀ rp).mp down
  have h2 := mul_le_mul_of_nonneg_right small vp.le
  have h3 := mul_le_mul_of_nonneg_right small (sq_nonneg v)
  have h4 := mul_le_mul_of_nonneg_right small (show 0 ≤ v^3 by positivity)
  have h5 : 0 ≤ v^5 := by positivity
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact low.trans_lt (mul_lt_mul_of_pos_right (by nlinarith only [vp,h2,h3]) rp)
  · apply (mul_le_mul_of_nonneg_left up p.le).trans
    nlinarith only [vp,h2,h3,h4]
  · apply (lt_inv_mul_iff₀ p).mpr
    apply lt_of_mul_lt_mul_left _ cap.le
    apply lt_of_lt_of_le _ low
    nlinarith only [h3,h5,show 0 < v^2 by positivity]
  · apply (inv_mul_lt_iff₀ p).mpr
    apply up.trans_lt
    nlinarith only [vp,h2,h3]

theorem cdy_window {Y R : ℚ} (large : 32 ≤ Y)
    (rp : 0 < R) (up : R ≤ 1 + 4/Y^3) (down : R⁻¹ ≤ 1 + 4/Y^3) :
    (1 < (1+1/Y)*R ∧ (1+1/Y)*R ≤ 1+2/Y) ∧
    (1-1/Y < (1+1/Y)⁻¹*R ∧ (1+1/Y)⁻¹*R < 1-16/(21*Y)) := by
  have yp : 0 < Y := by linarith
  have small : 32*(1/Y) ≤ 1 := by
    rw [←mul_div_assoc, mul_one, div_le_one yp]
    exact large
  have eq : 4/Y^3 = 4*(1/Y)^3 := by ring
  rw [eq] at up down
  rw [show 2/Y = 2*(1/Y) by ring, show 16/(21*Y) = 16/21*(1/Y) by ring]
  exact cdy_interval (by positivity) small rp up down

#print axioms cdy_interval
#print axioms cdy_window

end FiveSeedForest
