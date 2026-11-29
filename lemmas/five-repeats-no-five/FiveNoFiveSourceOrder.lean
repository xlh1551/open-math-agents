import FiveNoFiveSmallSources

namespace FiveNoFive

/-- The odd order divides one sixth of q-1 for every binary prime other
than 3. The cofactor 3 comes from the residue condition on ordinary primes. -/
theorem binary_six_order {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3)
    (hit : q ∣ 2 ^ (padicValNat 2 n) + 1) :
    6 * orderOf (-2 : ZMod q) ∣ q - 1 := by
  let : Fact q.Prime := ⟨qp⟩
  let d := orderOf (-2 : ZMod q)
  have a := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have da : d ∣ padicValNat 2 n := index_order odd hit
  have nc : Nat.Coprime 6 d := by
    have x : ¬2 ∣ d := fun dd => (show ¬2 ∣ padicValNat 2 n by omega) (dd.trans da)
    have y : ¬3 ∣ d := fun dd => (show ¬3 ∣ padicValNat 2 n by omega) (dd.trans da)
    exact Nat.Coprime.mul_left (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr x)
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr y)
  have qn := to_n qp q2 (hit.trans (seed D))
  have pm := Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩
  have ns : q ∉ S := fun m => repeated_avoids_seed D m hit
  have r := D.simpleResidue q pm q2 (simple D qp q2 qn ns)
  have not3 : ¬3 ∣ q := fun dv => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dv).symm
  have par := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  have six : 6 ∣ q-1 := by omega
  have nz : (2 : ZMod q) ≠ 0 := by
    change ¬((2 : ℕ) : ZMod q) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun dv => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp dv)
  exact nc.mul_dvd_of_dvd_of_dvd six (ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr nz))

theorem binary_gap {n q : ℕ} {S : Finset ℕ} (D : Data n S) (qp : q.Prime) (q2 : q ≠ 2)
    (small : q < 9259) (hit : q ∣ 2 ^ (padicValNat 2 n) + 1) : q = 3 ∨ q = 43 := by
  by_cases h3 : q = 3
  · exact Or.inl h3
  have a := D.residue
  have ord := index_order (Nat.odd_iff.mpr (by omega) : Odd (padicValNat 2 n)) hit
  have pred : 0 < q-1 := by have := qp.two_le; omega
  have bound := Nat.le_of_dvd pred (binary_six_order D qp q2 h3 hit)
  have dvd := small_divisor_index D ord (by omega)
  have pow7 : (-2 : ZMod q) ^ 7 = 1 := orderOf_dvd_iff_pow_eq_one.mp dvd
  have div : q ∣ 129 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at pow7 ⊢; linear_combination -pow7)
  change q ∣ 3 * 43 at div
  rcases qp.dvd_mul.mp div with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq qp (by norm_num1)).mp h)

theorem repeated_shift_gap {b e q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (high : 512 ∣ e)
    (hit : q ∣ 1 + b ^ e) : 12289 ≤ q := by
  obtain ⟨k,hk⟩ := shift_order (j := 9) qp q2 high hit
  by_contra! low
  change q-1 = 1024*k at hk
  have small : k < 12 := by omega
  have qpos := qp.two_le
  have eq : q = 1024*k+1 := by omega
  have table : ∀ i : Fin 12, i.val = 0 ∨
      ∃ p ∈ ([3,5,7,13,17,19,23,31,41,67] : List ℕ), 1 < p ∧ p < 1024*i.val+1 ∧ p ∣ 1024*i.val+1 := by
    decide +kernel
  rcases table ⟨k,small⟩ with zero|witness
  · change k = 0 at zero
    omega
  · obtain ⟨p,_,lo,hi,div⟩ := witness
    change p ∣ 1024*k+1 at div
    change p < 1024*k+1 at hi
    rw [← eq] at div hi
    rcases (Nat.dvd_prime qp).mp div with h|h <;> omega

end FiveNoFive
#print axioms FiveNoFive.binary_gap
#print axioms FiveNoFive.repeated_shift_gap
