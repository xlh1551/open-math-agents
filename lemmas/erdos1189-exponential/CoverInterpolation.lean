import CoveringGrowth
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Find

namespace Erdos1189.Enumeration
open Filter

/-- The sizes of the prime frames in the Star Fleet Math BBMST lower-bound release. -/
noncomputable def frameSize (m : ℕ) := (∑ i ∈ Finset.range m, (Nat.nth Nat.Prime i-1))+1

theorem frame_succ (m : ℕ) : frameSize (m+1) = frameSize m + (Nat.nth Nat.Prime m-1) := by
  simp [frameSize, Finset.sum_range_succ, Nat.add_right_comm]

theorem frame_large (m : ℕ) : m+1 ≤ frameSize m := by
  induction m with
  | zero => simp [frameSize]
  | succ m ih =>
    rw [frame_succ]
    have hp := (Nat.prime_nth_prime m).two_le
    omega

private theorem next_prime_le (i : ℕ) : Nat.nth Nat.Prime (i+1) ≤ 2*Nat.nth Nat.Prime i := by
  obtain ⟨q,hq,gt,lt⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime i).ne_zero
  have hqeq := Nat.nth_count hq
  have cmp : i < Nat.count Nat.Prime q := by
    apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
    simpa [hqeq] using gt
  calc
    _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := Nat.nth_monotone Nat.infinite_setOfPred_prime cmp
    _ ≤ _ := hqeq.trans_le lt

theorem frame_gap (m : ℕ) : frameSize (m+1) ≤ 3*frameSize m := by
  cases m with
  | zero => simp [frameSize,Nat.nth_prime_zero_eq_two]
  | succ n =>
    have prev : Nat.nth Nat.Prime n ≤ frameSize (n+1) := by
      rw [frame_succ]; have := frame_large n; omega
    have next := next_prime_le n
    rw [frame_succ (n+1)]
    omega

noncomputable def frameScale (k : ℕ) : ℝ := k * Real.sqrt ((k:ℝ) / Real.log ((k:ℝ)+1))

theorem bounded_scale {d k : ℕ} (hd : 1 ≤ d) (lo : d ≤ k) (hi : k ≤ 3*d) :
    frameScale k ≤ 6*frameScale d := by
  have lpos : 0 < Real.log ((d:ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1<d+1 by omega))
  have lk : Real.log ((d:ℝ)+1) ≤ Real.log ((k:ℝ)+1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right lo 1)
  have estimates : (k:ℝ)/Real.log ((k:ℝ)+1) ≤ 4*((d:ℝ)/Real.log ((d:ℝ)+1)) := by
    calc
      _ ≤ k / Real.log ((d:ℝ)+1) := div_le_div_of_nonneg_left (by positivity) lpos lk
      _ ≤ (4*d:ℝ) / Real.log ((d:ℝ)+1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show k≤4*d by omega)) lpos.le
      _ = _ := by ring
  have root := Real.sqrt_le_sqrt estimates
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt (4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at root
  unfold frameScale
  calc
    _ ≤ (3*d:ℝ) * (2*Real.sqrt ((d:ℝ)/Real.log ((d:ℝ)+1))) :=
      mul_le_mul (by exact_mod_cast hi) root (by positivity) (by positivity)
    _ = _ := by ring

/-- Any positive lower constant on the prime frames gives a lower constant at every
sufficiently large size for the project's count of irreducible modulus sets. -/
theorem lower_from_prime_frames (c : ℝ) (hc : 0 < c)
    (sparse : ∀ᶠ m : ℕ in atTop, c*frameScale (frameSize m) ≤ Real.log (irreducibleCount (frameSize m) : ℝ)) :
    ∀ᶠ k : ℕ in atTop, (c/6)*frameScale k ≤ Real.log (irreducibleCount k : ℝ) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp sparse
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tendsto_atTop.mp irreducibleCount_tendsto 1)
  let M := max a b
  apply eventually_atTop.mpr
  refine ⟨frameSize M,fun k hk => ?_⟩
  let m := Nat.findGreatest (fun j => frameSize j ≤ k) k
  have Msmall : M ≤ k := by have := frame_large M; omega
  have hm : M ≤ m := Nat.le_findGreatest Msmall hk
  have left : frameSize m ≤ k := Nat.findGreatest_spec (P := fun j => frameSize j ≤ k) Msmall hk
  have right : k < frameSize (m+1) := by
    by_contra! bad
    have self := frame_large (m+1)
    have impossible : m+1 ≤ m := Nat.le_findGreatest (by omega : m+1≤k) bad
    omega
  have scale := bounded_scale (by have := frame_large m; omega) left (right.le.trans (frame_gap m))
  have positive : 0 < (irreducibleCount (frameSize m):ℝ) := by
    have large := frame_large m
    have hbm := le_trans (le_max_right a b) hm
    exact_mod_cast (show 0 < irreducibleCount (frameSize m) from hb _ (by omega))
  have cmp : Real.log (irreducibleCount (frameSize m) : ℝ) ≤ Real.log (irreducibleCount k : ℝ) := Real.log_le_log positive (by exact_mod_cast irreducibleCount_monotone left)
  have hs := ha m ((le_max_left a b).trans hm)
  have multiplied := mul_le_mul_of_nonneg_left scale hc.le
  linarith only [multiplied,cmp,hs]

#print axioms lower_from_prime_frames
end Erdos1189.Enumeration
