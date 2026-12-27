import AndromedaMean

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

noncomputable def anmUpper (Z : ℕ → ℚ) (J T : ℕ) : Finset ℕ :=
  (Icc 1 J).filter fun i => 95*(T:ℚ)/128 < Z i

theorem anm_chebyshev {Z : ℕ → ℚ} {J T : ℕ} {μ : ℚ}
    (large : 2^21≤T) (small : μ≤47*(T:ℚ)/64)
    (moment : (∑ i∈Icc 1 J,(Z i-μ)^2) ≤ 3*(J:ℚ)*T) :
    40*(anmUpper Z J T).card≤J := by
  let S := anmUpper Z J T
  have sub : S⊆Icc 1 J := filter_subset _ _
  have thresholdNat : 1966080≤T := (by decide : 1966080≤2^21).trans large
  have threshold : (1966080:ℚ)≤(T:ℚ) := by exact_mod_cast thresholdNat
  have tp : (0:ℚ)<(T:ℚ) := by linarith only [threshold]
  have point (i : ℕ) (hi : i∈S) : ((T:ℚ)/128)^2≤(Z i-μ)^2 := by
    have excess : 95*(T:ℚ)/128 < Z i := (mem_filter.mp hi).2
    have gap : (T:ℚ)/128≤Z i-μ := by linarith only [small,excess]
    exact pow_le_pow_left₀ (by positivity) gap 2
  have mass : (S.card:ℚ)*((T:ℚ)/128)^2≤3*(J:ℚ)*T := calc
    _ = ∑ _i∈S, ((T:ℚ)/128)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i∈S, (Z i-μ)^2 := sum_le_sum point
    _ ≤ ∑ i∈Icc 1 J, (Z i-μ)^2 :=
      sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sq_nonneg (Z i-μ)
    _ ≤ _ := moment
  have cancel : (S.card:ℚ)*(T:ℚ)≤49152*(J:ℚ) := by
    apply le_of_mul_le_mul_right _ tp
    calc
      _ = 16384*((S.card:ℚ)*((T:ℚ)/128)^2) := by ring
      _ ≤ 16384*(3*(J:ℚ)*T) := mul_le_mul_of_nonneg_left mass (by norm_num)
      _ = _ := by ring
  have count : 40*(S.card:ℚ)≤(J:ℚ) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℚ)<49152)
    calc
      _ = (S.card:ℚ)*1966080 := by ring
      _ ≤ (S.card:ℚ)*(T:ℚ) := mul_le_mul_of_nonneg_left threshold (by positivity)
      _ ≤ _ := cancel
  change 40*S.card≤J
  exact_mod_cast count

#print axioms anm_chebyshev

end FiveSeedForest
