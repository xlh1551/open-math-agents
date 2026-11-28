import Erdos142WindowBounds
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! The exact logarithmic growth exponent of r_k(N), for every k ≥ 3,
follows from Behrend's lower bound and the interval cardinality upper bound.
The Roth-number interval shift also appears in the project's Kelley–Meka port.
Credit for the combination and project-definition transfer: @xlh1551. -/
namespace Erdos142WindowBounds
open OAI.Erdos3 Erdos142ExtremalBridge Filter Topology
local notation "r" => Set.IsAPOfLengthFree.maxCard

theorem roth_le_maxCard {k : ℕ} (hk : 3 ≤ k) (N : ℕ) : rothNumberNat N ≤ r k N := by
  classical
  have eq : addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
    rw [← Finset.Ico_add_one_right_eq_Icc,addRothNumber_Ico]
    simp
  obtain ⟨S,hs,card,hfree⟩ := addRothNumber_spec (Finset.Icc 1 N)
  rw [← eq, ← card, maxCard_eq _ _ (by omega)]
  apply card_le_extremal hs
  rintro ⟨a,d,hd,hh⟩
  have h := hfree (hh 0 (by omega)) (hh 1 (by omega)) (hh 2 (by omega)) (by omega)
  omega

theorem behrend_le_maxCard {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ r k N :=
  (Behrend.roth_lower_bound (N:=N)).trans (Nat.cast_le.mpr (roth_le_maxCard hk N))

theorem maxCard_le_length {k : ℕ} (hk : 1 < k) (N : ℕ) : r k N ≤ N := by
  classical
  rw [maxCard_eq _ _ hk]
  apply Finset.sup_le
  intro S hS
  exact (Finset.card_mono (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)).trans_eq
    (Nat.card_Icc 1 N)

theorem log_ratio_bounds {k N : ℕ} (hk : 3 ≤ k) (hn : 1 < N) :
    1 - 4 / Real.sqrt (Real.log N) ≤ Real.log (r k N) / Real.log N ∧
      Real.log (r k N) / Real.log N ≤ 1 := by
  have pos : 0 < (N : ℝ) := by positivity
  have lg : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have sq := Real.sqrt_pos.mpr lg
  have low := Real.log_le_log (mul_pos pos (Real.exp_pos _)) (behrend_le_maxCard hk N)
  rw [Real.log_mul pos.ne' (Real.exp_pos _).ne',Real.log_exp] at low
  have dim := (Nat.cast_le (α:=ℝ)).mpr (maxCard_le_length (by omega : 1<k) N)
  have rp : 0 < (r k N : ℝ) := (mul_pos pos (Real.exp_pos _)).trans_le (behrend_le_maxCard hk N)
  constructor
  · apply (le_div_iff₀ lg).mpr
    have id : (1-4/Real.sqrt (Real.log (N:ℝ))) * Real.log N =
        Real.log N - 4*Real.sqrt (Real.log N) := by
      field_simp [sq.ne']
      nlinarith [Real.sq_sqrt lg.le]
    rw [id]
    linarith
  · apply (div_le_iff₀ lg).mpr
    simpa using Real.log_le_log rp dim

theorem log_growth_exponent {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun N : ℕ => Real.log (r k N) / Real.log N) atTop (𝓝 1) := by
  have escape : Tendsto (fun N : ℕ => Real.sqrt (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have vanish : Tendsto (fun N : ℕ => 4 / Real.sqrt (Real.log (N:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop escape
  have low : Tendsto (fun N : ℕ => 1-4 / Real.sqrt (Real.log (N:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub vanish
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (tendsto_const_nhds (x:=(1:ℝ)))
  · filter_upwards [eventually_gt_atTop 1] with N hN using (log_ratio_bounds hk hN).1
  · filter_upwards [eventually_gt_atTop 1] with N hN using (log_ratio_bounds hk hN).2
end Erdos142WindowBounds
#print axioms Erdos142WindowBounds.roth_le_maxCard
#print axioms Erdos142WindowBounds.behrend_le_maxCard
#print axioms Erdos142WindowBounds.maxCard_le_length
#print axioms Erdos142WindowBounds.log_ratio_bounds
#print axioms Erdos142WindowBounds.log_growth_exponent
