import OddFiveMobiusDamping
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Totient

namespace OddFiveSeeds

/-- Any cyclotomic product system at a complex argument of absolute value
√2 has individual factors exceeding one at odd indices with totient ≥8. -/
theorem complex_factor_large (z : ℂ) (rad : ‖z‖^2=2) (F : ℕ → ℂ)
    (split : ∀ j, 0<j → ∏ d∈j.divisors,F d = z^j-1)
    {d : ℕ} (odd : Odd d) (large : 8≤d.totient) : 1 < ‖F d‖ := by
  have norm1 : ‖(1:ℂ)‖=1 := by simp [Complex.norm_def]
  let r := ‖z‖
  have rp : 1<r := by dsimp [r]; nlinarith [norm_nonneg z]
  have r0 : 0<r := by linarith
  have recip : r⁻¹ ≤ (71/100:ℝ) := by
    rw [←one_div,div_le_iff₀ r0]
    change ‖z‖^2=2 at rad
    change 1≤_ * ‖z‖
    nlinarith only [rad,norm_nonneg z,sq_nonneg (‖z‖-100/71)]
  let f := fun j : ℕ => ‖F j‖/r^(j.totient)
  let g := fun j : ℕ => ‖z^j-1‖/r^j
  have zl (j : ℕ) (jp : 0<j) : 0<‖z^j-1‖ := by
    apply norm_pos_iff.mpr
    intro h
    have eq := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp h)
    have bad : r^j=1 := by simpa [r,Complex.norm_pow,norm1] using eq
    exact (ne_of_gt (one_lt_pow₀ rp jp.ne')) bad
  have fp (j : ℕ) (jp : 0<j) : f j≠0 := by
    apply div_ne_zero _ (pow_ne_zero _ r0.ne')
    apply norm_ne_zero_iff.mpr
    exact fun eq => (zl j jp).ne' (by
      rw [←split j jp,Finset.prod_eq_zero (Nat.mem_divisors.mpr ⟨dvd_rfl,jp.ne'⟩) eq,norm_zero])
  have gp (j : ℕ) (jp : 0<j) : 0<g j := div_pos (zl _ jp) (pow_pos r0 _)
  have prod (j : ℕ) (jp : 0<j) : ∏ k∈j.divisors,f k = g j := by
    dsimp only [f,g]
    rw [Finset.prod_div_distrib,←Complex.norm_prod,Finset.prod_pow_eq_pow_sum, Nat.sum_totient,split j jp]
  have margin (j : ℕ) : (r^j)⁻¹ ≤ (71/100:ℝ)^j := by
    rw [←inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr r0.le) recip _
  have lower (j : ℕ) (_ : 0<j) : 1-(71/100:ℝ)^j ≤ g j := by
    apply (sub_le_sub_left (margin j) 1).trans
    apply (le_div_iff₀ (pow_pos r0 j)).mpr
    rw [sub_mul,one_mul,inv_mul_cancel₀ (pow_ne_zero _ r0.ne')]
    simpa only [r,Complex.norm_pow,norm1] using norm_sub_norm_le (z^j) (1:ℂ)
  have upper (j : ℕ) (_ : 0<j) : g j ≤ 1+(71/100:ℝ)^j := by
    apply le_trans _ (add_le_add_right (margin j) 1)
    apply (div_le_iff₀ (pow_pos r0 j)).mpr
    rw [add_mul,one_mul,inv_mul_cancel₀ (pow_ne_zero _ r0.ne')]
    simpa only [r,Complex.norm_pow,norm1] using norm_sub_le (z^j) (1:ℂ)
  have fraction := mobius_damping f g fp gp prod lower upper odd
  have den : (16:ℝ) ≤ r^d.totient := by
    have eq : r^8=16 := by
      change r^2=2 at rad
      calc r^8 = (r^2)^4 := by ring
           _ = 16 := by rw [rad]; norm_num
    exact eq ▸ pow_le_pow_right₀ rp.le large
  have fin := (lt_div_iff₀ (pow_pos r0 _)).mp fraction
  nlinarith only [den,fin]

#print axioms complex_factor_large
end OddFiveSeeds
