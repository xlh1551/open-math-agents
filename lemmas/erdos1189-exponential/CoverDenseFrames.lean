import CoverExponentialLower

/-!
# Removing the fixed interpolation loss

The explicit nth-prime envelope and the lower count on selected sizes are from
Colin Snyder and Star Fleet Math. We show that consecutive sizes have relative
gap tending to zero and interpolate their lower bound to every large size.
-/

namespace Erdos1189.Enumeration
open Filter

private theorem square_le_pow_two (t : ℕ) (ht : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    nlinarith [Nat.mul_le_mul_left t ht]

private theorem logScale_small (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * PrimeQuantitative.logScale n ≤ n := by
  apply eventually_atTop.mpr
  refine ⟨2^(2*A+4),fun n hn => ?_⟩
  let t := Nat.log 2 (n+1)
  have ht : 2*A+4 ≤ t := Nat.le_log_of_pow_le (by decide) (by omega)
  have hp : t^2 ≤ n+1 := (square_le_pow_two t (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
  change A*(t+1) ≤ n
  nlinarith [Nat.mul_le_mul_left t ht]

private theorem prime_floor (m : ℕ) : m+2 ≤ Nat.nth Nat.Prime m := by
  induction m with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ m ih =>
    have step : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
    omega

private theorem frame_quadratic (m : ℕ) : m^2 ≤ 2*frameSize m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [frame_succ]
    have h := prime_floor m
    have h' : m+1 ≤ Nat.nth Nat.Prime m-1 := by omega
    nlinarith

/-- Each successive increment eventually fits an arbitrary number of times into its frame. -/
theorem relative_frame_gap (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, A * (Nat.nth Nat.Prime m - 1) ≤ frameSize m := by
  obtain ⟨K,hK⟩ := PrimeQuantitative.eventually_nth_prime_le_envelope
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1,logScale_small (64*A)] with m hm hmpos hL
  have env := hK m hm
  unfold PrimeQuantitative.primeEnvelope at env
  have ma : m+1 ≤ 2*m := by omega
  have eq : 2*A*(16*(m+1)*PrimeQuantitative.logScale m) ≤ m^2 := by
    nlinarith [Nat.mul_le_mul_left m hL, Nat.mul_le_mul_right (32*A*PrimeQuantitative.logScale m) ma]
  have h := frame_quadratic m
  have p := Nat.mul_le_mul_left (2*A) env
  have small := Nat.mul_le_mul_left (2*A) (Nat.sub_le (Nat.nth Nat.Prime m) 1)
  have bound := small.trans (p.trans (eq.trans h))
  rw [Nat.mul_assoc] at bound
  omega

private theorem close_scale {d k : ℕ} {r : ℝ} (hd : 1 ≤ d) (lo : d ≤ k)
    (hr : 1 ≤ r) (hi : (k:ℝ) ≤ r*d) :
    frameScale k ≤ r^2 * frameScale d := by
  have pos : 0 < Real.log ((d:ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1 < d+1 by omega))
  have logs : Real.log ((d:ℝ)+1) ≤ Real.log ((k:ℝ)+1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right lo 1)
  have hr0 : 0 ≤ r := by linarith
  have sq : r ≤ r^2 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)]
  have frac : (k:ℝ)/Real.log ((k:ℝ)+1) ≤ r^2*((d:ℝ)/Real.log ((d:ℝ)+1)) := by
    calc
      _ ≤ k / Real.log ((d:ℝ)+1) := div_le_div_of_nonneg_left (by positivity) pos logs
      _ ≤ (r^2*d) / Real.log ((d:ℝ)+1) :=
        div_le_div_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_right sq (by positivity))) pos.le
      _ = _ := by ring
  have bound := Real.sqrt_le_sqrt frac
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0] at bound
  unfold frameScale
  calc
    _ ≤ (r*d)*(r*Real.sqrt ((d:ℝ)/Real.log ((d:ℝ)+1))) :=
      mul_le_mul hi bound (by positivity) (by positivity)
    _ = _ := by ring

/-- Interpolate a positive lower coefficient on the prime frames with arbitrarily small loss. -/
theorem lower_from_dense_frames {c d : ℝ} (hd : 0 < d) (hdc : d < c)
    (sparse : ∀ᶠ m : ℕ in atTop, c*frameScale (frameSize m) ≤
      Real.log (irreducibleCount (frameSize m) : ℝ)) :
    ∀ᶠ k : ℕ in atTop, d*frameScale k ≤ Real.log (irreducibleCount k : ℝ) := by
  let ε := min 1 ((c-d)/(3*d))
  have εpos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hdc) (by positivity))
  have εle : ε ≤ 1 := min_le_left _ _
  have margin : ε * (3*d) ≤ c-d :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have sq : ε^2 ≤ ε := by nlinarith [mul_nonneg εpos.le (sub_nonneg.mpr εle)]
  have constant : d * (1+ε)^2 ≤ c := by nlinarith [mul_le_mul_of_nonneg_left sq hd.le]
  obtain ⟨A,hA⟩ := exists_nat_ge (1/ε)
  have large : 1 ≤ (A:ℝ)*ε := (div_le_iff₀ εpos).mp hA
  have eventual := sparse.and ((relative_frame_gap A).and
    ((tendsto_atTop.mp irreducibleCount_tendsto 1).mono (fun m hm =>
      hm.trans (irreducibleCount_monotone (by have := frame_large m; omega : m ≤ frameSize m)))))
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventual
  apply eventually_atTop.mpr
  refine ⟨frameSize M,fun k hk => ?_⟩
  let m := Nat.findGreatest (fun j => frameSize j ≤ k) k
  have Mk : M ≤ k := by have := frame_large M; omega
  have Mm : M ≤ m := Nat.le_findGreatest Mk hk
  have lo : frameSize m ≤ k := Nat.findGreatest_spec (P := fun j => frameSize j ≤ k) Mk hk
  have next : k < frameSize (m+1) := by
    by_contra! bad
    have size := frame_large (m+1)
    have : m+1 ≤ m := Nat.le_findGreatest (by omega : m+1≤k) bad
    omega
  obtain ⟨hs,hgap,hpos⟩ := hM m Mm
  let inc := Nat.nth Nat.Prime m - 1
  have xgap : (A:ℝ)*(inc:ℝ) ≤ frameSize m := by exact_mod_cast hgap
  have xinc : (inc:ℝ) ≤ ε*(frameSize m:ℝ) := by
    calc
      _ = 1*(inc:ℝ) := by simp
      _ ≤ ((A:ℝ)*ε)*inc := mul_le_mul_of_nonneg_right large (by positivity)
      _ = ε*((A:ℝ)*inc) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left xgap εpos.le
  rw [frame_succ] at next
  have xnext : (k:ℝ) ≤ (frameSize m:ℝ)+inc := by exact_mod_cast next.le
  have hi : (k:ℝ) ≤ (1+ε)*(frameSize m:ℝ) := by linarith
  have scales := close_scale (by have := frame_large m; omega) lo (by linarith : 1 ≤ 1+ε) hi
  have framepos : 0 ≤ frameScale (frameSize m) := by unfold frameScale; positivity
  have ipos : 0 < (irreducibleCount (frameSize m):ℝ) := by exact_mod_cast hpos
  calc
    _ ≤ d*((1+ε)^2*frameScale (frameSize m)) := mul_le_mul_of_nonneg_left scales hd.le
    _ = (d*(1+ε)^2)*frameScale (frameSize m) := by ring
    _ ≤ c*frameScale (frameSize m) := mul_le_mul_of_nonneg_right constant framepos
    _ ≤ _ := hs
    _ ≤ Real.log (irreducibleCount k : ℝ) :=
      Real.log_le_log ipos (by exact_mod_cast irreducibleCount_monotone lo)

theorem log_count_lower_near_frame_constant {d : ℝ} (hd : 0 < d) (hu : d < Real.log 2 / 4096) :
    ∀ᶠ k : ℕ in atTop, d*frameScale k ≤ Real.log (irreducibleCount k : ℝ) := by
  apply lower_from_dense_frames hd hu
  obtain ⟨M,hM⟩ := BBMSTLower.eventually_log_irreducible_count_lower
  refine eventually_atTop.mpr ⟨M,fun m hm => ?_⟩
  rw [← sfm_count_eq]
  exact hM m hm

#print axioms relative_frame_gap
#print axioms lower_from_dense_frames
#print axioms log_count_lower_near_frame_constant
end Erdos1189.Enumeration
