import SizeCountBridge
import Research.BBMSTLowerBounds

/-!
# A lower bound at all sufficiently large cardinalities
The finite-family lower bound along prime frame sizes is from Colin Snyder's
Star Fleet Math BBMST lower update for Erdős 1189. See BBMSTLowerBounds.lean.
-/

namespace Erdos1189.Enumeration
open Filter

theorem log_count_lower_all_sizes :
    ∀ᶠ k : ℕ in atTop, (Real.log 2 / 24576) * frameScale k ≤ Real.log (irreducibleCount k : ℝ) := by
  have sparse : ∀ᶠ m : ℕ in atTop,
      (Real.log 2 / 4096) * frameScale (frameSize m) ≤ Real.log (irreducibleCount (frameSize m) : ℝ) := by
    obtain ⟨M,hM⟩ := BBMSTLower.eventually_log_irreducible_count_lower
    refine eventually_atTop.mpr ⟨M,fun m hm => ?_⟩
    rw [← sfm_count_eq]
    exact hM m hm
  have pass := lower_from_prime_frames (Real.log 2 / 4096) (by positivity) sparse
  simpa only [div_div,show (4096:ℝ)*6 = 24576 by norm_num] using pass

theorem exponential_lower_all_sizes :
    ∀ᶠ k : ℕ in atTop, Real.exp ((Real.log 2 / 24576) *
    ((k:ℝ) * Real.sqrt ((k:ℝ) / Real.log ((k:ℝ)+1)))) ≤ irreducibleCount k := by
  filter_upwards [log_count_lower_all_sizes,tendsto_atTop.mp irreducibleCount_tendsto 1] with k h hk
  simpa [frameScale, Real.exp_log (show 0 < (irreducibleCount k:ℝ) by exact_mod_cast hk)] using Real.exp_le_exp.mpr h

#print axioms log_count_lower_all_sizes
#print axioms exponential_lower_all_sizes
end Erdos1189.Enumeration
