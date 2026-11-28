import Erdos142GrowthExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace Erdos142ExponentObstruction
open Filter Topology Real Erdos142WindowBounds
local notation "r" => Set.IsAPOfLengthFree.maxCard

/-- Compare a proposed stretched-exponential upper bound against the
certified Behrend lower bound at each finite scale. -/
theorem normalized {k : ℕ} (hk : 3≤k) {C c ε : ℝ} (hC : 0<C)
    (h : ∀ N : ℕ, 2≤N → (r k N : ℝ) ≤ C*N*exp (-c*(log N)^ε))
    {N : ℕ} (hn : 2≤N) :
    c*(log N)^(ε-1/2) ≤ 4 + log C / √(log N) := by
  have np : 0<(N:ℝ) := by positivity
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast hn)
  have sq := sqrt_pos.mpr lp
  have raw := (behrend_le_maxCard hk N).trans (h N hn)
  have logBound := log_le_log (mul_pos np (exp_pos _)) raw
  rw [log_mul np.ne' (exp_pos _).ne',log_exp,log_mul (mul_pos hC np).ne' (exp_pos _).ne',
    log_mul hC.ne' np.ne',log_exp] at logBound
  rw [rpow_sub lp,← sqrt_eq_rpow,mul_div_assoc']
  apply (div_le_iff₀ sq).mpr
  rw [add_mul,div_mul_cancel₀ _ sq.ne']
  linarith

/-- The power in such an upper bound is at most one half. At one half, the
decay constant is at most the constant in Mathlib's Behrend construction. -/
theorem sharp_power_constraint {k : ℕ} (hk : 3≤k) {C c ε : ℝ} (hC : 0<C) (hc : 0<c)
    (h : ∀ N : ℕ, 2≤N → (r k N : ℝ) ≤ C*N*exp (-c*(log N)^ε)) :
    ε ≤ 1/2 ∧ (ε=1/2 → c≤4) := by
  have logs : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have vanish : Tendsto (fun N : ℕ => log C / √(log (N:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp logs)
  have limit : Tendsto (fun N : ℕ => 4 + log C / √(log (N:ℝ))) atTop (𝓝 4) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(4:ℝ))).add vanish
  constructor
  · by_contra! big
    have blow : Tendsto (fun N : ℕ => c*(log (N:ℝ))^(ε-1/2)) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : 0<ε-1/2)).comp logs).const_mul_atTop hc
    obtain ⟨N,hn,gt,lt⟩ := ((eventually_ge_atTop (2:ℕ)).and
      ((blow.eventually_gt_atTop 5).and (limit.eventually (gt_mem_nhds (by norm_num : (4:ℝ)<5))))).exists
    have point := normalized hk hC h hn
    linarith
  · intro eq
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=c)) limit
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N hn
    simpa only [eq,sub_self,rpow_zero,mul_one] using normalized hk hC h hn

end Erdos142ExponentObstruction
#print axioms Erdos142ExponentObstruction.normalized
#print axioms Erdos142ExponentObstruction.sharp_power_constraint
