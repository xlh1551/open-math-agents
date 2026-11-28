import TensorUniversalGenericBound
import Mathlib.Analysis.SpecificLimits.Basic

namespace TensorEventualThreshold
open CriticalTensor TensorFixedSlice Arxiv.«0805.3777» Filter
open scoped Topology

private theorem parity_band (n b t g : ℕ) (hn : 7≤n) (hb : n≤b)
    (rank : IsGenericRank [n,b+2*t,b+2*t+1] g) : n*t ≤ g ∧ g ≤ n*t+b*(b+1) := by
  have eq : n-3+3=n := by omega
  have lower := baseline_le (n-3) (b+2*t) (by omega)
  have grow := baseline_growth (n-3) b t (by omega)
  rw [eq] at lower grow
  rw [grow] at lower
  have caps (j : ℕ) : threshold n (b+2*j) ≤ b*(b+1)+n*j := by
    induction j with
    | zero => simpa using (threshold_iff n b _).mp (grid n b (b+1))
    | succ j ih =>
      have st := threshold_step n (b+2*j) hn (by omega)
      simpa only [Nat.mul_succ,Nat.add_assoc] using st.trans (Nat.add_le_add_right ih n)
  obtain ⟨U,hu,du,hU⟩ := rank
  obtain ⟨V,_,dv,hV⟩ := TensorRankBand.consecutive_band
    (fun {_ _ _ _} sp => CriticalReduction.upper_of_witness sp)
    CriticalReduction.lower_of_count (by omega : 2≤n) (by omega : 1≤b+2*t)
    ((threshold_iff n (b+2*t) _).mpr (le_refl _))
  obtain ⟨X,hx,hv⟩ := dv.inter_open_nonempty U hu du.nonempty
  obtain ⟨lo,hi⟩ := hV X hv
  rw [hU X hx] at lo hi
  exact ⟨by omega,by have := caps t; omega⟩

theorem normalized_rank (n : ℕ) (hn : 7≤n) (g : ℕ → ℕ)
    (generic : ∀ m, n≤m → IsGenericRank [n,m,m+1] (g m)) :
    Tendsto (fun m : ℕ => (g m : ℝ)/m) atTop (𝓝 ((n:ℝ)/2)) := by
  let C : ℝ := (n+1 : ℕ)*(n+2 : ℕ)
  have err : Tendsto (fun m : ℕ => C/(m:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
  have lower := (tendsto_const_nhds (x:=(n:ℝ)/2) (f:=atTop (α:=ℕ))).sub err
  have upper := (tendsto_const_nhds (x:=(n:ℝ)/2) (f:=atTop (α:=ℕ))).add err
  rw [sub_zero] at lower
  rw [add_zero] at upper
  have band : ∀ᶠ m : ℕ in atTop, (n:ℝ)/2-C/(m:ℝ) ≤ (g m:ℝ)/m ∧
      (g m:ℝ)/m ≤ (n:ℝ)/2+C/(m:ℝ) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    let b := n+(m-n)%2
    let t := (m-b)/2
    have be : n≤b ∧ b≤n+1 := by dsimp [b]; omega
    have me : m=b+2*t := by dsimp [b,t]; omega
    have q := generic m hm
    rw [me] at q
    have bounds := parity_band n b t (g (b+2*t)) hn be.1 q
    rw [← me] at bounds
    have lo : (n:ℝ)*t ≤ g m := by exact_mod_cast bounds.1
    have hi : (g m:ℝ) ≤ (n:ℝ)*t+(b:ℝ)*(b+1) := by exact_mod_cast bounds.2
    have mm : (m:ℝ)=(b:ℝ)+2*(t:ℝ) := by exact_mod_cast me
    have bcap : (b:ℝ)*(b+1) ≤ C := by
      dsimp [C]
      exact_mod_cast Nat.mul_le_mul be.2 (show b+1≤n+2 by omega)
    have ncap : (n:ℝ)*b ≤ C := by
      dsimp [C]
      exact_mod_cast Nat.mul_le_mul (show n≤n+1 by omega) (show b≤n+2 by omega)
    have mpos : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
    constructor
    · rw [sub_div' (ne_of_gt mpos),div_le_div_iff_of_pos_right mpos]
      nlinarith [congrArg (fun x : ℝ => (n:ℝ)*x) mm,show (0:ℝ)≤C by positivity]
    · rw [add_div' C ((n:ℝ)/2) (m:ℝ) (ne_of_gt mpos),div_le_div_iff_of_pos_right mpos]
      nlinarith [congrArg (fun x : ℝ => (n:ℝ)*x) mm,show (0:ℝ)≤(n:ℝ)*b by positivity]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper (band.mono fun _ h => h.1) (band.mono fun _ h => h.2)
end TensorEventualThreshold
#print axioms TensorEventualThreshold.normalized_rank
