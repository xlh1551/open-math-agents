import OddFiveDamping
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace OddFiveSeeds
open scoped ArithmeticFunction.Moebius

theorem mobius_damping (f g : ℕ → ℝ) (fpos : ∀ j, 0<j → f j≠0) (gpos : ∀ j, 0<j → 0<g j)
    (split : ∀ j, 0<j → ∏ k ∈ j.divisors, f k = g j)
    (lower : ∀ j, 0<j → 1-(71/100:ℝ)^j ≤ g j)
    (upper : ∀ j, 0<j → g j ≤ 1+(71/100:ℝ)^j) {n : ℕ} (hn : Odd n) : 1/16 < f n := by
  have nz : 0<n := by have := Nat.odd_iff.mp hn; omega
  have inv := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero fpos
    (fun j hj => (gpos j hj).ne')).mp split n nz
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b ^ μ a)] at inv
  rw [← inv]
  apply (odd_damping_product n.divisors (fun j hj => hn.of_dvd_nat (Nat.dvd_of_mem_divisors hj))).trans_le
  apply Finset.prod_le_prod
  · intro j _
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · intro j hj
    have pos := Nat.pos_of_mem_divisors hj
    rcases ArithmeticFunction.moebius_eq_or (n/j) with eq|eq|eq <;> rw [eq]
    · simp only [zpow_zero]
      exact sub_le_self _ (by positivity)
    · simpa only [zpow_one] using lower j pos
    · rw [zpow_neg_one]
      rw [←one_div,le_div_iff₀ (gpos j pos),mul_comm]
      have h := mul_le_mul_of_nonneg_right (upper j pos)
        (sub_nonneg.mpr (pow_le_one₀ (by norm_num : 0≤(71/100:ℝ)) (by norm_num) (n:=j)))
      nlinarith only [h,sq_nonneg ((71/100:ℝ)^j)]

#print axioms mobius_damping
end OddFiveSeeds
