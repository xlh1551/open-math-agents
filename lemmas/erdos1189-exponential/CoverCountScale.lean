import CoverDenseFrames

namespace Erdos1189.Enumeration
open Filter

/-- The lower estimate in the same normalization as the BBMST upper-bound question. -/
theorem bbmst_order_lower {d : ℝ} (hd : 0 < d) (hu : d < Real.log 2 / 4096) :
    ∀ᶠ k : ℕ in atTop, d*((k:ℝ)^(3/2:ℝ) / Real.sqrt (Real.log k)) ≤
      Real.log (irreducibleCount k : ℝ) := by
  let b := (d+Real.log 2 / 4096)/2
  have db : d < b := by dsimp [b]; linarith
  have bu : b < Real.log 2 / 4096 := by dsimp [b]; linarith
  have bp : 0 < b := hd.trans db
  have gap : 0 < b^2-d^2 := by nlinarith [mul_pos (sub_pos.mpr db) (add_pos bp hd)]
  have logs : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_count_lower_near_frame_constant bp bu,eventually_ge_atTop 2,
    tendsto_atTop.mp logs (d^2 * Real.log 2 / (b^2-d^2))] with k bound hk enoughLog
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have kp : 0 < (k:ℝ) := by positivity
  have lpos := Real.log_pos hk'
  have plus : 0 < Real.log ((k:ℝ)+1) := Real.log_pos (by linarith)
  have incr : Real.log ((k:ℝ)+1) ≤ Real.log 2 + Real.log k := by
    rw [← Real.log_mul (by norm_num) kp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have big := (div_le_iff₀ gap).mp enoughLog
  have sq : d^2 * Real.log ((k:ℝ)+1) ≤ b^2 * Real.log k := by
    nlinarith [mul_le_mul_of_nonneg_left incr (sq_nonneg d)]
  have roots := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_mul (sq_nonneg d),Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hd.le,Real.sqrt_sq bp.le] at roots
  have ratio := (div_le_div_iff₀ (Real.sqrt_pos.2 lpos) (Real.sqrt_pos.2 plus)).mpr roots
  have pow_eq : (k:ℝ)^(3/2:ℝ) = k*Real.sqrt k := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add kp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have scale : frameScale k = (k:ℝ)^(3/2:ℝ) / Real.sqrt (Real.log ((k:ℝ)+1)) := by
    rw [pow_eq,frameScale,Real.sqrt_div kp.le,mul_div_assoc]
  rw [scale] at bound
  calc
    _ = (k:ℝ)^(3/2:ℝ)*(d/Real.sqrt (Real.log k)) := by ring
    _ ≤ (k:ℝ)^(3/2:ℝ)*(b/Real.sqrt (Real.log ((k:ℝ)+1))) := mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = b*((k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log ((k:ℝ)+1))) := by ring
    _ ≤ _ := bound

#print axioms bbmst_order_lower
end Erdos1189.Enumeration
