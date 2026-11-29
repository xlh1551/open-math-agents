import FiveOddComplete
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace FiveNoFive

/-- An odd prime in a shifted power inherits a factor of two in its order
beyond the specified dyadic divisor of the exponent. -/
theorem shift_order {z e q j : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (mult : 2 ^ j ∣ e) (hit : q ∣ 1 + z ^ e) : 2 ^ (j + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨qp⟩
  obtain ⟨u, rfl⟩ := mult
  rw [Nat.mul_comm (2 ^ j) u, pow_mul] at hit
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at v
  have neg : ((z : ZMod q) ^ u) ^ (2 ^ j) = -1 := by linear_combination v
  have nz : (z : ZMod q) ^ u ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at neg
    simp at neg
  have full : orderOf ((z : ZMod q) ^ u) = 2 ^ (j + 1) := by
    apply orderOf_eq_prime_pow (p := 2) (n := j)
    · rw [neg]
      intro eq
      have two : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -eq
      exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp two))
    · rw [pow_succ, pow_mul, neg]
      norm_num
  simpa [full] using ZMod.orderOf_dvd_card_sub_one nz

/-- For odd binary exponent, -2 is a square at every odd prime of the
binary factor. -/
theorem binary_source_mod_eight {a q : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (odd : Odd a) (hit : q ∣ 1 + 2 ^ a) : q % 8 = 1 ∨ q % 8 = 3 := by
  let : Fact q.Prime := ⟨qp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  obtain ⟨k, rfl⟩ := odd
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at v
  refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add]
  rw [show k+1+(k+1) = (2*k+1)+1 by omega, pow_succ]
  linear_combination -2 * v

private theorem strong_repeated {n p : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13 ∣ n)
    (pm : p ∈ S) (ne : p ≠ 11) : 512 ∣ n.factorization p := by
  have cases : p = 17 ∨ p = 19 ∨ p = 41 ∨ p = 53 ∨ p = 79 := by
    rcases D.shape with h|h <;> rw [h] at pm <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at pm <;> tauto
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact exp17_512 D h13 pm
  · exact dvd_trans (by decide : 512 ∣ 8192) (raisedExp19 D pm)
  · exact dvd_trans (by decide : 512 ∣ 8192) (raisedExp41 D pm)
  · exact dvd_trans (by decide : 512 ∣ 8192) (raisedExp53 D pm)
  · exact dvd_trans (by decide : 512 ∣ 4096) (raisedExp79 D pm)

private theorem source_from_ordinary {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (q2 : q ≠ 2) (qn : q ∣ n) (binary : ¬q ∣ 1 + 2 ^ (padicValNat 2 n))
    (repeats : ∀ p ∈ S, ¬q ∣ 1 + p ^ n.factorization p) :
    ∃ p ∈ ordinary n S, q ∣ p + 1 := by
  have total := valuation_sum D qp q2
  have pos := qp.factorization_pos_of_dvd D.perfect.2.ne' qn
  have someSource : ∃ p ∈ n.primeFactors, 0 < value n p q := by
    by_contra! no
    have empty := Finset.sum_eq_zero (s := n.primeFactors) (f := fun p => value n p q)
      (fun p pm => Nat.eq_zero_of_le_zero (no p pm))
    omega
  obtain ⟨p, pm, src⟩ := someSource
  have hit : q ∣ 1 + p ^ n.factorization p := by
    by_contra h
    exact src.ne' (Nat.factorization_eq_zero_of_not_dvd h)
  have p2 : p ≠ 2 := by
    rintro rfl
    exact binary (by simpa only [Nat.factorization_def n Nat.prime_two] using hit)
  have ns : p ∉ S := fun ps => repeats p ps hit
  refine ⟨p, Finset.mem_filter.mpr ⟨pm, p2, ns⟩, ?_⟩
  simpa only [simple D (Nat.prime_of_mem_primeFactors pm) p2
    (Nat.dvd_of_mem_primeFactors pm) ns, pow_one, Nat.add_comm 1] using hit

/-- If the binary factor and the shifted 11-power miss q, the other
repeated primes can supply q only at residue 1 modulo 1024. -/
theorem ordinary_source_of_misses {n q : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13 ∣ n)
    (qp : q.Prime) (q2 : q ≠ 2) (qn : q ∣ n) (res : ¬1024 ∣ q - 1)
    (binary : ¬q ∣ 1 + 2 ^ (padicValNat 2 n))
    (eleven : ¬q ∣ 1 + 11 ^ n.factorization 11) :
    ∃ p ∈ ordinary n S, q ∣ p + 1 := by
  apply source_from_ordinary D qp q2 qn binary
  intro p pm hit
  by_cases h : p = 11
  · exact eleven (h ▸ hit)
  · exact res (shift_order (j := 9) qp q2 (strong_repeated D h13 pm h) hit)

private theorem binary_misses {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (q2 : q ≠ 2) (r : q % 8 = 5 ∨ q % 8 = 7) :
    ¬q ∣ 1 + 2 ^ (padicValNat 2 n) := by
  intro hit
  have a := D.residue
  have b := binary_source_mod_eight qp q2 (Nat.odd_iff.mpr (by omega)) hit
  omega

/-- The residue 7 requires an ordinary source for either support, even
when 13 is absent. -/
theorem source_of_seven_mod_eight {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (qn : q ∣ n) (r : q % 8 = 7) :
    ∃ p ∈ ordinary n S, q ∣ p + 1 := by
  have q2 : q ≠ 2 := by omega
  apply source_from_ordinary D qp q2 qn (binary_misses D qp q2 (Or.inr r))
  intro p pm hit
  have h := repeated_shift_source D pm qp q2 hit
  omega

/-- In the 41-support or at exponent two for 11, every ordinary prime
in either nonsquare class has a unique ordinary source, except possibly 61. -/
theorem unique_source_of_nonsquare {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n)
    (mode : S = {11,17,19,41,79} ∨ n.factorization 11 = 2)
    (qm : q ∈ ordinary n S) (ne61 : q ≠ 61) (r : q % 8 = 5 ∨ q % 8 = 7) :
    ∃! p, p ∈ ordinary n S ∧ q ∣ p + 1 := by
  obtain ⟨mem, q2, ns⟩ := Finset.mem_filter.mp qm
  obtain ⟨qp, qn, _⟩ := Nat.mem_primeFactors.mp mem
  have notDiv : ¬1024 ∣ q - 1 := by omega
  have no11 : ¬q ∣ 1 + 11 ^ n.factorization 11 := by
    intro d
    rcases mode with shape|e
    · have mult := dvd_trans (by decide : 512 ∣ 2048) (exp11_2048_of_41 D shape big h13)
      exact notDiv (shift_order (j := 9) qp q2 mult d)
    · rw [e] at d
      change q ∣ 2 * 61 at d
      rcases qp.dvd_mul.mp d with d|d
      · exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
      · exact ne61 ((Nat.prime_dvd_prime_iff_eq qp (by norm_num1)).mp d)
  obtain ⟨p, pm, hit⟩ := ordinary_source_of_misses D h13 qp q2 qn notDiv
    (binary_misses D qp q2 r) no11
  obtain ⟨pin, p2, ps⟩ := Finset.mem_filter.mp pm
  exact ⟨p, ⟨pm,hit⟩, fun t ht => ordinary_owner D qp q2 ns (Nat.prime_of_mem_primeFactors pin)
    p2 ps (Nat.dvd_of_mem_primeFactors pin) hit t ht.1 ht.2⟩

end FiveNoFive
