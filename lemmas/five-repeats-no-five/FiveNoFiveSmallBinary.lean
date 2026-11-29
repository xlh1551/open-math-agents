import FiveNoFiveSmallIndices

namespace FiveNoFive
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def covered_index (k : ℕ) : Bool :=
  let d := 6 * k + 1
  d == 1 || d == 7 || excludedIndices.contains d || complementIndices.contains d ||
    additionalIndices.contains d || [5,7,11,13,17,19,23,29,31,37].any
      (fun p => decide (1 < p ∧ p < d ∧ p ∣ d))

private theorem finite_prime_cover (d : ℕ) (small : d < 1543) (dp : d.Prime) (r : d % 6 = 1) :
    d = 7 ∨ d ∈ excludedIndices ∨ d ∈ complementIndices ∨ d ∈ additionalIndices := by
  have table : (List.range 257).all covered_index = true := by decide +kernel
  have ok := List.all_eq_true.mp table (d/6) (List.mem_range.mpr (by omega))
  have eq : 6 * (d / 6) + 1 = d := by omega
  simp only [covered_index, eq, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
  rcases ok with (((((one|seven)|old)|comp)|extra)|composite)
  · exact (dp.ne_one one).elim
  · exact Or.inl seven
  · exact Or.inr (Or.inl old)
  · exact Or.inr (Or.inr (Or.inl comp))
  · exact Or.inr (Or.inr (Or.inr extra))
  · obtain ⟨p, _, h⟩ := List.any_eq_true.mp composite
    obtain ⟨lo, hi, dvd⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime dp).mp dvd with h|h <;> omega

/-- Among primes less than 1543, only 7 can divide the binary exponent. -/
theorem small_prime_index {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dp : d.Prime) (da : d ∣ padicValNat 2 n) (small : d < 1543) : d = 7 := by
  rcases finite_prime_cover d small dp (index_one_mod_six D dp da) with h|h|h|h
  · exact h
  · exact (checked_indices d h D da).elim
  · exact (excluded_complement_indices d h D da).elim
  · exact (excluded_extra d h D da).elim

theorem small_divisor_index {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (da : d ∣ padicValNat 2 n) (small : d < 1543) : d ∣ 7 := by
  have a := D.residue
  have apos : 0 < padicValNat 2 n := by omega
  have dp := Nat.pos_of_dvd_of_pos da apos
  by_cases one : d = 1
  · simp [one]
  have seven := small_prime_index D (Nat.minFac_prime one) ((Nat.minFac_dvd d).trans da)
    ((Nat.minFac_le dp).trans_lt small)
  have sevenDiv : 7 ∣ d := seven ▸ Nat.minFac_dvd d
  obtain ⟨k,hk⟩ := sevenDiv
  have kd : k ∣ d := hk ▸ dvd_mul_left _ _
  have kp := Nat.pos_of_dvd_of_pos kd dp
  by_cases k1 : k = 1
  · simp [hk, k1]
  have again := small_prime_index D (Nat.minFac_prime k1) ((Nat.minFac_dvd k).trans (kd.trans da))
    ((Nat.minFac_le kp).trans_lt ((Nat.le_of_dvd dp kd).trans_lt small))
  have k7 : 7 ∣ k := again ▸ Nat.minFac_dvd k
  have square : 49 ∣ d := hk ▸ Nat.mul_dvd_mul_left 7 k7
  exact (additionalIndex49 D (square.trans da)).elim

/-- The only possible odd prime divisors of the binary factor below
3087 are 3 and 43. -/
theorem small_binary_source {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (q2 : q ≠ 2) (small : q < 3087)
    (hit : q ∣ 2 ^ (padicValNat 2 n) + 1) : q = 3 ∨ q = 43 := by
  let : Fact q.Prime := ⟨qp⟩
  let d := orderOf (-2 : ZMod q)
  have a := D.residue
  have apos : 0 < padicValNat 2 n := by omega
  have oddA : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have da : d ∣ padicValNat 2 n := index_order oddA hit
  have dp := Nat.pos_of_dvd_of_pos da apos
  have oddD := oddA.of_dvd_nat da
  have nz : (2 : ZMod q) ≠ 0 := by
    change ¬((2 : ℕ) : ZMod q) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun dv => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp dv)
  obtain ⟨k,hk⟩ := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr nz)
  change q-1 = d*k at hk
  have pred : 0 < q-1 := by have := qp.two_le; omega
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
  have evenK : Even k := by
    by_contra h
    have oddProduct := Nat.odd_iff.mp (oddD.mul (Nat.not_even_iff_odd.mp h))
    rw [← hk] at oddProduct
    have := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
    omega
  have k2 : 2 ≤ k := by obtain ⟨b, hb⟩ := evenK; omega
  have twice := Nat.mul_le_mul_left d k2
  rw [← hk] at twice
  have seven := small_divisor_index D da (by omega)
  have pow7 : (-2 : ZMod q) ^ 7 = 1 := orderOf_dvd_iff_pow_eq_one.mp seven
  have div : q ∣ 129 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    norm_num at pow7 ⊢
    linear_combination -pow7)
  change q ∣ 3 * 43 at div
  rcases qp.dvd_mul.mp div with t|t
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp t)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq qp (by norm_num1)).mp t)
end FiveNoFive
#print axioms FiveNoFive.small_binary_source
