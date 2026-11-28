import FormalConjectures.ErdosProblems.«1189»
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A prime-counting lower bound for irreducible covering sets

Let I(k) count irreducible covering sets of k distinct moduli as in Erdős problem 1189.
For every k, I(k) + 1 is at least the number of primes up to (k+1)/2. In particular,
I(k) tends to infinity. For every k ≥ 12, Chebyshev’s explicit prime bound gives
I(k) ≥ k log(2) / (8 log(k)). The proof starts with Sun's example for each odd prime p,
which has exactly 2p−1 moduli, then doubles it until it has size k. The odd prime
p remains detectable in the final set, so different primes yield different sets.

The proof of Simpson's bound is by @marcusbuffett, merged project PR #1211. The
proof of Sun's irreducible-set theorem is by @vkascheev, merged PR #860. Their
proofs are included with renamed final declarations so the result checks independently
of the open conjecture file's proof placeholders.

The fixed-residue doubling operation is Proposition 6 of Agrawal, Bhatia, Gupta,
Lamb, Lott, Rice and Ward, Integers 24A (2024), doi:10.5281/zenodo.11352544.
The project already contains a parity proof for reassigned residues by @marcusbuffett
(PR #20705, following Jeff Pickhardt and the Omniscience Research Agent). The
Star Fleet Math release for Erdős 1189 also proves count monotonicity in
Research/CountMonotone.lean, and gives a stronger lower bound along selected sizes.
The independent Lean implementation here combines the doubling and Sun constructions
into explicit lower bounds for every size in the project's irreducibleCount definition.
-/

/-! Simpson's bound for irreducible covering sets, through the theorem of Crittenden and
Vanden Eynden: arithmetic progressions with moduli in `N` that cover `2 ^ N.card` consecutive
integers cover every integer. -/

namespace SimpsonBound

open Polynomial

/-- A sum of `s.card` exponential sequences with nonzero bases that vanishes at `s.card`
consecutive integers vanishes at every integer. -/
theorem expsum_vanish {ι : Type*} (s : Finset ι) (b ω : ι → ℂ) (hω : ∀ i ∈ s, ω i ≠ 0) (x : ℤ)
    (h : ∀ z : ℤ, x ≤ z → z < x + s.card → ∑ i ∈ s, b i * ω i ^ z = 0) :
    ∀ z : ℤ, ∑ i ∈ s, b i * ω i ^ z = 0 := by
  classical
  have hdeg : (∏ i ∈ s, (X - C (ω i))).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hmonic : (∏ i ∈ s, (X - C (ω i))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hc0 : (∏ i ∈ s, (X - C (ω i))).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    simpa using hω i hi
  have hroot : ∀ i ∈ s, (∏ j ∈ s, (X - C (ω j))).eval (ω i) = 0 := by
    intro i hi
    rw [eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hlead : (∏ i ∈ s, (X - C (ω i))).coeff s.card = 1 := by
    have := hmonic.coeff_natDegree
    rwa [hdeg] at this
  have hrec : ∀ z : ℤ, ∑ t ∈ Finset.range (s.card + 1),
      (∏ i ∈ s, (X - C (ω i))).coeff t * ∑ i ∈ s, b i * ω i ^ (z + (t : ℤ)) = 0 := by
    intro z
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have h1 : ∀ t ∈ Finset.range (s.card + 1),
        (∏ j ∈ s, (X - C (ω j))).coeff t * (b i * ω i ^ (z + (t : ℤ)))
          = b i * ω i ^ z * ((∏ j ∈ s, (X - C (ω j))).coeff t * ω i ^ t) := by
      intro t _
      rw [zpow_add₀ (hω i hi), zpow_natCast]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : ∑ t ∈ Finset.range (s.card + 1), (∏ j ∈ s, (X - C (ω j))).coeff t * ω i ^ t
        = (∏ j ∈ s, (X - C (ω j))).eval (ω i) := by
      rw [eval_eq_sum_range, hdeg]
    rw [h2, hroot i hi, mul_zero]
  have hfwd : ∀ j : ℕ, ∑ i ∈ s, b i * ω i ^ (x + (j : ℤ)) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < s.card
      · exact h _ (by omega) (by omega)
      · rw [not_lt] at hj
        have hr := hrec (x + ((j - s.card : ℕ) : ℤ))
        rw [Finset.sum_range_succ] at hr
        have hz : ∑ t ∈ Finset.range s.card, (∏ i ∈ s, (X - C (ω i))).coeff t *
            ∑ i ∈ s, b i * ω i ^ (x + ((j - s.card : ℕ) : ℤ) + (t : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          rw [Finset.mem_range] at ht
          have e : x + ((j - s.card : ℕ) : ℤ) + (t : ℤ) = x + ((j - s.card + t : ℕ) : ℤ) := by
            push_cast; ring
          rw [e, ih _ (by omega), mul_zero]
        rw [hz, zero_add, hlead, one_mul] at hr
        have e : x + ((j - s.card : ℕ) : ℤ) + (s.card : ℤ) = x + (j : ℤ) := by
          rw [Nat.cast_sub hj]; ring
        rwa [e] at hr
  have hall : ∀ j : ℕ, ∀ z : ℤ, x - j ≤ z → ∑ i ∈ s, b i * ω i ^ z = 0 := by
    intro j
    induction j with
    | zero =>
      intro z hz
      have e : z = x + ((z - x).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by simpa using hz)]; ring
      rw [e]
      exact hfwd _
    | succ j ih =>
      intro z hz
      by_cases hz' : x - j ≤ z
      · exact ih z hz'
      · have hr := hrec z
        rw [Finset.sum_range_succ'] at hr
        have hz0 : ∑ t ∈ Finset.range s.card, (∏ i ∈ s, (X - C (ω i))).coeff (t + 1) *
            ∑ i ∈ s, b i * ω i ^ (z + ((t + 1 : ℕ) : ℤ)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          rw [ih _ (by push_cast at hz ⊢; omega), mul_zero]
        rw [hz0, zero_add] at hr
        simpa [hc0] using hr
  intro z
  refine hall (x - z).toNat z ?_
  have := Int.self_le_toNat (x - z)
  omega

/-- Crittenden--Vanden Eynden: residue classes with moduli in `N` that cover `2 ^ N.card`
consecutive integers cover all the integers. -/
theorem covers_of_covers_window (N : Finset ℕ) (hpos : ∀ m ∈ N, 0 < m) (a : ℕ → ℤ) (x : ℤ)
    (hcov : ∀ z : ℤ, x ≤ z → z < x + 2 ^ N.card → ∃ m ∈ N, z ≡ a m [ZMOD m]) :
    ∀ z : ℤ, ∃ m ∈ N, z ≡ a m [ZMOD m] := by
  classical
  have hne : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I / m) ≠ 0 := fun m => Complex.exp_ne_zero _
  have hiff : ∀ z : ℤ, (∃ m ∈ N, z ≡ a m [ZMOD m]) ↔
      ∏ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m)) = 0 := by
    intro z
    rw [Finset.prod_eq_zero_iff]
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [sub_eq_zero, eq_comm,
      (Complex.isPrimitiveRoot_exp m (hpos m hm).ne').zpow_eq_one_iff_dvd, Int.modEq_iff_dvd,
      dvd_sub_comm]
  have hexp : ∀ z : ℤ, ∏ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m))
      = ∑ t ∈ N.powerset, (∏ m ∈ t, (-(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m)))) *
          (∏ m ∈ t, Complex.exp (2 * Real.pi * Complex.I / m)) ^ z := by
    intro z
    have h1 : ∀ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m))
        = (-(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m)) *
            Complex.exp (2 * Real.pi * Complex.I / m) ^ z) + 1 := by
      intro m _
      rw [sub_eq_add_neg z, zpow_add₀ (hne m)]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_zpow]
  have key := expsum_vanish N.powerset
    (fun t => ∏ m ∈ t, (-(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m))))
    (fun t => ∏ m ∈ t, Complex.exp (2 * Real.pi * Complex.I / m))
    (fun t _ => Finset.prod_ne_zero_iff.mpr fun m _ => hne m) x (by
      intro z hz1 hz2
      rw [← hexp, ← hiff]
      apply hcov z hz1
      simpa [Finset.card_powerset] using hz2)
  intro z
  rw [hiff, hexp]
  exact key z

end SimpsonBound

theorem Erdos1189.Enumeration.simpsonBound (M : Finset ℕ) (hM : Erdos1189.IsIrreducibleCoveringSet M) : ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  intro n hn
  obtain ⟨⟨hgt, a, ha⟩, hirr⟩ := hM
  by_contra hlt
  rw [not_le] at hlt
  apply hirr (M.erase n) (Finset.erase_ssubset hn)
  refine ⟨fun m hm => hgt m (Finset.mem_of_mem_erase hm), a, ?_⟩
  apply SimpsonBound.covers_of_covers_window (M.erase n)
    (fun m hm => by have := hgt m (Finset.mem_of_mem_erase hm); omega) a (a n + 1)
  intro z hz1 hz2
  obtain ⟨m, hm, hmz⟩ := ha z
  refine ⟨m, Finset.mem_erase.mpr ⟨?_, hm⟩, hmz⟩
  rintro rfl
  rw [Finset.card_erase_of_mem hn] at hz2
  have hd : (m : ℤ) ∣ z - a m := Int.modEq_iff_dvd.mp hmz.symm
  have h1 := Int.le_of_dvd (by omega) hd
  have h2 : ((2 : ℤ) ^ (M.card - 1)) < m := by exact_mod_cast hlt
  omega

namespace SunCover

open Erdos1189

private def moduli (p n : ℕ) : Finset ℕ :=
  ((2 ^ n * p).divisors.filter (1 < ·))

private lemma mem_moduli {p n m : ℕ} (hp : p.Prime) :
    m ∈ moduli p n ↔
      (∃ i : ℕ, 0 < i ∧ i ≤ n ∧ m = 2 ^ i) ∨
      (∃ i : ℕ, i ≤ n ∧ m = 2 ^ i * p) := by
  simp only [moduli, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨c, hc⟩, -⟩, hm⟩
    have hprod : p ∣ m * c := by rw [← hc]; exact dvd_mul_left _ _
    rcases hp.dvd_mul.mp hprod with ⟨d, hd⟩ | ⟨d, hd⟩
    · have heq : 2 ^ n = d * c := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        simpa [hd, mul_assoc, mul_comm, mul_left_comm] using hc
      obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨c, heq⟩
      exact Or.inr ⟨i, hi, by rw [hd, hi', mul_comm]⟩
    · have heq : 2 ^ n = m * d := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        simpa [hd, mul_assoc, mul_comm, mul_left_comm] using hc
      obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨d, heq⟩
      refine Or.inl ⟨i, ?_, hi, hi'⟩
      by_contra! h
      have : i = 0 := by omega
      simp [hi', this] at hm
  · have hne : 2 ^ n * p ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne_zero
    rintro (⟨i, hi, hin, rfl⟩ | ⟨i, hin, rfl⟩)
    · refine ⟨⟨(pow_dvd_pow 2 hin).trans (dvd_mul_right _ _), hne⟩, ?_⟩
      exact one_lt_pow₀ (by decide) (Nat.ne_of_gt hi)
    · refine ⟨⟨mul_dvd_mul_right (pow_dvd_pow 2 hin) p, hne⟩, ?_⟩
      exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p (by positivity))

private lemma dyadic_not_zero (n : ℕ) :
    ¬ (2 : ℤ) ^ n ≡ 0 [ZMOD (2 : ℤ) ^ (n + 1)] := by
  intro h
  have h' : (2 : ℤ) ^ n * 1 ≡ (2 : ℤ) ^ n * 0 [ZMOD (2 : ℤ) ^ n * 2] := by
    simpa [pow_succ] using h
  have h'' := Int.ModEq.mul_left_cancel' (show (2 : ℤ) ^ n ≠ 0 by positivity) h'
  exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 2]) h''

private lemma avoid_powers (a : ℕ → ℤ) (n : ℕ) :
    ∃ r : ℤ, ∀ k < n, ¬ r ≡ a (2 ^ (k + 1)) [ZMOD (2 : ℤ) ^ (k + 1)] := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    by_cases h : r ≡ a (2 ^ (n + 1)) [ZMOD (2 : ℤ) ^ (n + 1)]
    · have hs : r + (2 : ℤ) ^ n ≡ r [ZMOD (2 : ℤ) ^ n] :=
        Int.add_modEq_right
      refine ⟨r + (2 : ℤ) ^ n, fun k hk hz => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
      · exact hr k hkn ((hs.of_dvd (pow_dvd_pow 2 (Nat.succ_le_of_lt hkn))).symm.trans hz)
      · have hshift : r + (2 : ℤ) ^ k ≡ r + 0 [ZMOD (2 : ℤ) ^ (k + 1)] := by
          simpa only [add_zero] using hz.trans h.symm
        exact dyadic_not_zero k (hshift.add_left_cancel' r)
    · refine ⟨r, fun k hk => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
      · exact hr k hkn
      · exact h

private lemma cover_powers (z : ℤ) (n : ℕ) :
    (∃ k < n, z ≡ (2 : ℤ) ^ k [ZMOD (2 : ℤ) ^ (k + 1)]) ∨
    z ≡ 0 [ZMOD (2 : ℤ) ^ n] := by
  induction n with
  | zero => exact Or.inr (by simpa using Int.modEq_one)
  | succ n ih =>
    rcases ih with ⟨k, hk, hz⟩ | hz
    · exact Or.inl ⟨k, by omega, hz⟩
    · obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hz
      by_cases h : q ≡ 0 [ZMOD 2]
      · exact Or.inr (by simpa [hq, pow_succ] using h.mul_left' (c := (2 : ℤ) ^ n))
      · have h' : q ≡ 1 [ZMOD 2] := by
          change ¬ q % 2 = 0 % 2 at h
          change q % 2 = 1 % 2
          omega
        exact Or.inl ⟨n, Nat.lt_succ_self _, by
          simpa [hq, pow_succ] using h'.mul_left' (c := (2 : ℤ) ^ n)⟩

private lemma missing_residue {p j : ℕ} (hp : 0 < p) (hj : j < p) (a : ℕ → ℤ) :
    ∃ t : ℤ, ∀ i < p, i ≠ j → ¬ t ≡ a i [ZMOD (p : ℤ)] := by
  let s := (Finset.range p).erase j
  let f : ℕ → ℕ := fun i => (a i % (p : ℤ)).toNat
  have hcard : (s.image f).card < (Finset.range p).card := by
    have hle := Finset.card_image_le (s := s) (f := f)
    have hs : s.card = p - 1 := by
      simp [s, Finset.card_erase_of_mem (Finset.mem_range.mpr hj)]
    rw [hs] at hle
    simp only [Finset.card_range]
    omega
  obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have htp : (t : ℤ) < (p : ℤ) := by exact_mod_cast Finset.mem_range.mp ht
  have hp' : (p : ℤ) ≠ 0 := by positivity
  refine ⟨t, fun i hi hij he => ht' (Finset.mem_image.mpr ⟨i, ?_, ?_⟩)⟩
  · exact Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr hi⟩
  · change (a i % (p : ℤ)).toNat = t
    rw [← he.eq, Int.emod_eq_of_lt (by positivity) htp]
    simp

private lemma is_covering {p n : ℕ} (hp : p.Prime) (hn : p = n + 1)
    (hc : (2 ^ n : ℕ).Coprime p)
    (hpow : ∀ k : ℕ, ¬ p ∣ (2 : ℕ) ^ k) :
    IsCoveringSet (moduli p n) := by
  obtain ⟨y, hy⟩ := Int.mod_coprime hc
  have hy' : (2 : ℤ) ^ n * y ≡ 1 [ZMOD (p : ℤ)] := by exact_mod_cast hy
  let a : ℕ → ℤ := fun m =>
    if p ∣ m then (2 : ℤ) ^ n * y * (Nat.log 2 (m / p) : ℤ)
    else ((m / 2 : ℕ) : ℤ)
  refine ⟨fun m hm => (Finset.mem_filter.mp hm).2, a, fun z => ?_⟩
  rcases cover_powers z n with ⟨k, hk, hz⟩ | hz
  · refine ⟨2 ^ (k + 1), (mem_moduli hp).mpr (Or.inl ⟨k + 1, by omega, by omega, rfl⟩), ?_⟩
    rw [show a (2 ^ (k + 1)) = (2 : ℤ) ^ k by
      simp only [a, if_neg (hpow (k + 1))]
      rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < (2 : ℕ))] <;> simp]
    exact_mod_cast hz
  · obtain ⟨t, ht, htz⟩ := Int.existsUnique_equiv_nat z (b := (p : ℤ)) (by exact_mod_cast hp.pos)
    have htn : t ≤ n := by omega
    have ht' : a (2 ^ t * p) = (2 : ℤ) ^ n * y * (t : ℤ) := by
      simp [a, Nat.mul_div_cancel _ hp.pos, Nat.log_pow (by decide : 1 < (2 : ℕ))]
    have hz₁ : z ≡ a (2 ^ t * p) [ZMOD (2 : ℤ) ^ t] := by
      apply (hz.of_dvd (pow_dvd_pow 2 htn)).trans
      rw [ht', Int.modEq_comm, Int.modEq_zero_iff_dvd]
      exact ((pow_dvd_pow 2 htn).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    have hz₂ : z ≡ a (2 ^ t * p) [ZMOD (p : ℤ)] := by
      rw [ht']
      exact htz.symm.trans (by simpa using (hy'.mul_right (t : ℤ)).symm)
    have hcop : ((2 : ℤ) ^ t).natAbs.Coprime (p : ℤ).natAbs := by
      simpa using (hp.coprime_iff_not_dvd.mpr (hpow t)).symm
    refine ⟨2 ^ t * p, (mem_moduli hp).mpr (Or.inr ⟨t, htn, rfl⟩), ?_⟩
    exact_mod_cast (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hz₁, hz₂⟩

private lemma not_covering_subset {p n : ℕ} (hp : p.Prime) (hn : p = n + 1)
    (hc : (2 ^ n : ℕ).Coprime p) (N : Finset ℕ) (hN : N ⊂ moduli p n) :
    ¬ IsCoveringSet N := by
  rintro ⟨-, a, ha⟩
  obtain ⟨m, hm, hmN⟩ := (Finset.ssubset_iff_of_subset hN.subset).mp hN
  have havoids : ∃ (r : ℤ) (j : ℕ), j < p ∧
      (∀ k < n, 2 ^ (k + 1) ∈ N → ¬ r ≡ a (2 ^ (k + 1)) [ZMOD (2 : ℤ) ^ (k + 1)]) ∧
      (2 ^ j * p ∈ N → ¬ r ≡ a (2 ^ j * p) [ZMOD (2 : ℤ) ^ j]) := by
    rcases (mem_moduli hp).mp hm with ⟨i, hi, hin, rfl⟩ | ⟨i, hin, rfl⟩
    · -- Use the missing power of two to exclude the largest modulus divisible by p.
      let b : ℕ → ℤ := fun d => if d = 2 ^ i then a (2 ^ n * p) else a d
      obtain ⟨r, hr⟩ := avoid_powers b n
      refine ⟨r, n, by omega, ?_, fun _ hz => ?_⟩
      · intro k hk hkN
        have hne : 2 ^ (k + 1) ≠ (2 : ℕ) ^ i := fun he => hmN (he ▸ hkN)
        simpa [b, hne] using hr k hk
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
        exact hr k (by omega) (by
          simpa [b] using hz.of_dvd (pow_dvd_pow 2 hin))
    · obtain ⟨r, hr⟩ := avoid_powers a n
      exact ⟨r, i, by omega, fun k hk _ => hr k hk, fun hi => (hmN hi).elim⟩
  obtain ⟨r, j, hj, hr, hside⟩ := havoids
  obtain ⟨t, ht⟩ := missing_residue hp.pos hj (fun i => a (2 ^ i * p))
  obtain ⟨y, hy⟩ := Int.mod_coprime hc
  have hy' : (2 : ℤ) ^ n * y ≡ 1 [ZMOD (p : ℤ)] := by exact_mod_cast hy
  let z := r + (2 : ℤ) ^ n * (y * (t - r))
  have hzr : z ≡ r [ZMOD (2 : ℤ) ^ n] := Int.modEq_add_fac_self
  have hzt : z ≡ t [ZMOD (p : ℤ)] := by
    have h := (hy'.mul_right (t - r)).add_left r
    have hleft : r + (2 : ℤ) ^ n * y * (t - r) = z := by simp [z, mul_assoc]
    have hright : r + 1 * (t - r) = t := by ring
    rwa [hleft, hright] at h
  obtain ⟨d, hd, hz⟩ := ha z
  rcases (mem_moduli hp).mp (hN.subset hd) with ⟨i, hi, hin, rfl⟩ | ⟨i, hin, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    have hz' : z ≡ a (2 ^ (k + 1)) [ZMOD (2 : ℤ) ^ (k + 1)] := by exact_mod_cast hz
    exact hr k (by omega) hd ((hzr.of_dvd (pow_dvd_pow 2 hin)).symm.trans hz')
  · have hz' : z ≡ a (2 ^ i * p) [ZMOD (2 : ℤ) ^ i * (p : ℤ)] := by exact_mod_cast hz
    by_cases hij : i = j
    · subst i
      exact hside hd ((hzr.of_dvd (pow_dvd_pow 2 hin)).symm.trans (hz'.of_mul_right _))
    · exact ht i (by omega) hij (hzt.symm.trans (hz'.of_mul_left _))

private theorem irreducible (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) := by
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact (by decide : ¬ Odd (2 : ℕ)) hodd
  have hpow : ∀ k : ℕ, ¬ p ∣ (2 : ℕ) ^ k :=
    fun _ h => hp2 (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h)
  have hn : p = (p - 1) + 1 := by have := hp.pos; omega
  have hc : (2 ^ (p - 1) : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (hpow _)).symm
  exact ⟨is_covering hp hn hc hpow, fun N => not_covering_subset hp hn hc N⟩

end SunCover

theorem Erdos1189.Enumeration.sunSetIrreducible (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    Erdos1189.IsIrreducibleCoveringSet ((2^(p-1)*p).divisors.filter (1 < ·)) := by
  exact SunCover.irreducible p hp hodd

namespace Erdos1189.Enumeration

/-- The modulus 2 covers the odd integers and the doubled system covers the even ones. -/
def doubleModuli (M : Finset ℕ) : Finset ℕ := insert 2 (M.image (2 * ·))

theorem double_covers (M : Finset ℕ) (h : IsCoveringSet M) : IsCoveringSet (doubleModuli M) := by
  obtain ⟨good,a,cover⟩ := h
  constructor
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · decide
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
      have := good m hm
      omega
  · refine ⟨fun d => if d = 2 then 1 else 2*a (d/2),?_⟩
    intro z
    by_cases odd : z%2=1
    · exact ⟨2,Finset.mem_insert_self ..,by simpa [Int.ModEq] using odd⟩
    · obtain ⟨m,hm,hz⟩ := cover (z/2)
      refine ⟨2*m,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hm,rfl⟩),?_⟩
      have big := good m hm
      have ne : 2*m ≠ 2 := by omega
      simp only [if_neg ne,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.cast_mul,Nat.cast_ofNat]
      have ez : z = 2*(z/2) := by omega
      simpa only [← ez] using (hz.mul_left' (c := (2:ℤ)))

private def parityPart (M N : Finset ℕ) (a : ℕ → ℤ) (p : ℤ) :=
  M.filter (fun m => 2*m ∈ N ∧ a (2*m) ≡ p [ZMOD 2])

private theorem parityPart_cover (M N : Finset ℕ) (good : ∀ m ∈ M, 1<m)
    (sub : N ⊆ doubleModuli M) (a : ℕ → ℤ)
    (cover : ∀ z : ℤ, ∃ d ∈ N, z ≡ a d [ZMOD (d:ℤ)])
    (p : ℤ) (avoid : 2 ∈ N → ¬ p ≡ a 2 [ZMOD 2]) :
    IsCoveringSet (parityPart M N a p) := by
  refine ⟨fun m hm => good m (Finset.mem_filter.mp hm).1,fun m => (a (2*m)-p)/2,?_⟩
  intro z
  obtain ⟨d,hd,hz⟩ := cover (2*z+p)
  rcases Finset.mem_insert.mp (sub hd) with rfl | him
  · exact (avoid hd (by simpa [Int.ModEq,Int.add_emod] using hz)).elim
  · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp him
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp hz
    push_cast at hq
    have rearr : a (2*m) = 2*(z + (m:ℤ)*q) + p := by linarith only [hq]
    refine ⟨m,Finset.mem_filter.mpr ⟨hm,hd,?_⟩,?_⟩
    · rw [rearr]
      simp [Int.ModEq,Int.add_emod]
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨q,?_⟩
      change (a (2*m)-p)/2-z = (m:ℤ)*q
      rw [rearr]
      omega

theorem double_irreducible (M : Finset ℕ) (irr : IsIrreducibleCoveringSet M) :
    IsIrreducibleCoveringSet (doubleModuli M) := by
  refine ⟨double_covers M irr.1,?_⟩
  rintro N sub ⟨_,a,cover⟩
  have full (p : ℤ) (avoid : 2 ∈ N → ¬ p ≡ a 2 [ZMOD 2]) :
      ∀ m ∈ M, 2*m ∈ N ∧ a (2*m) ≡ p [ZMOD 2] := by
    have hP := parityPart_cover M N irr.1.1 sub.le a cover p avoid
    have eq : parityPart M N a p = M := by
      by_contra ne
      exact irr.2 _ (ssubset_of_subset_of_ne (Finset.filter_subset _ _) ne) hP
    intro m hm
    exact (Finset.mem_filter.mp (eq.symm ▸ hm : m ∈ parityPart M N a p)).2
  let p := a 2 + 1
  have fp := full p (fun _ => by simp [p,Int.ModEq]; omega)
  by_cases two : 2 ∈ N
  · apply sub.not_ge
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | him
    · exact two
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp him
      exact (fp m hm).1
  · have other := full (p+1) (fun h => (two h).elim)
    obtain ⟨m,hm,_⟩ := irr.1.2.choose_spec 0
    have bad := (fp m hm).2.symm.trans (other m hm).2
    change p%2 = (p+1)%2 at bad
    omega

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

private theorem mem_double (M : Finset ℕ) {m : ℕ} (hm : 1 < m) :
    2*m ∈ doubleModuli M ↔ m ∈ M := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h
      have : d = m := by omega
      simpa [this] using hd
  · intro h
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,h,rfl⟩)

theorem card_double (M : Finset ℕ) (good : ∀ m ∈ M, 1<m) :
    (doubleModuli M).card = M.card + 1 := by
  have fresh : 2 ∉ M.image (2*·) := by
    intro h
    obtain ⟨m,hm,eq⟩ := Finset.mem_image.mp h
    have := good m hm
    omega
  simp only [doubleModuli,Finset.card_insert_of_notMem fresh]
  rw [Finset.card_image_of_injective _ (by intro a b h; change 2*a = 2*b at h; omega)]

theorem irreducible_finite (k : ℕ) :
    {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k}.Finite := by
  apply ((Finset.Icc 2 (2^(k-1))).powersetCard k).finite_toSet.subset
  rintro M ⟨irr,hk⟩
  apply Finset.mem_powersetCard.mpr
  exact ⟨fun m hm => Finset.mem_Icc.mpr ⟨irr.1.1 m hm,by simpa [hk] using simpsonBound M irr m hm⟩,hk⟩

theorem count_le_succ (k : ℕ) : irreducibleCount k ≤ irreducibleCount (k+1) := by
  unfold irreducibleCount
  refine Set.ncard_le_ncard_of_injOn doubleModuli ?_ ?_ (irreducible_finite _)
  · rintro M ⟨irr,hk⟩
    exact ⟨double_irreducible M irr,(card_double M irr.1.1).trans (by rw [hk])⟩
  · rintro M ⟨hm,_⟩ N ⟨hn,_⟩ eq
    ext m
    constructor
    · intro ha
      have big := hm.1.1 m ha
      exact (mem_double N big).mp (eq ▸ (mem_double M big).mpr ha)
    · intro hb
      have big := hn.1.1 m hb
      exact (mem_double M big).mp (eq.symm ▸ (mem_double N big).mpr hb)

theorem irreducibleCount_monotone : Monotone irreducibleCount :=
  monotone_nat_of_le_succ count_le_succ

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration
open Filter
private def primeSet (p : ℕ) := (2^(p-1)*p).divisors.filter (1 < ·)

/-- The chosen prime is exactly the odd prime dividing any member of the modulus set. -/
private def marked (p : ℕ) (M : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ((∃ m ∈ M, q ∣ m) ↔ q = p)

private theorem marked_base {p : ℕ} (hp : p.Prime) : marked p (primeSet p) := by
  intro q hq hne
  constructor
  · rintro ⟨m,hm,dvd⟩
    have h := dvd.trans (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
    rcases hq.dvd_mul.mp h with left | right
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow left))).elim
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp right
  · rintro rfl
    exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left ..,Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne_zero⟩,hp.one_lt⟩,dvd_rfl⟩

private theorem marked_double {p : ℕ} {M : Finset ℕ} (mark : marked p M) :
    marked p (doubleModuli M) := by
  intro q hq odd
  rw [← mark q hq odd]
  constructor
  · rintro ⟨d,hd,h⟩
    rcases Finset.mem_insert.mp hd with rfl | hi
    · exact (odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).elim
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
      rcases hq.dvd_mul.mp h with bad | good
      · exact (odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp bad)).elim
      · exact ⟨m,hm,good⟩
  · rintro ⟨m,hm,h⟩
    exact ⟨2*m,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hm,rfl⟩),h.trans (dvd_mul_left ..)⟩

private theorem primeSet_card {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    (primeSet p).card = 2*p-1 := by
  have pos : 0 < 2^(p-1)*p := Nat.mul_pos (by positivity) hp.pos
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr odd.symm
  have eq : primeSet p = (2^(p-1)*p).divisors.erase 1 := by
    ext m
    simp only [primeSet,Finset.mem_filter,Finset.mem_erase]
    have posm (h : m ∈ (2^(p-1)*p).divisors) := Nat.pos_of_mem_divisors h
    constructor
    · rintro ⟨hm,big⟩
      exact ⟨by omega,hm⟩
    · rintro ⟨ne,hm⟩
      exact ⟨hm,by have := posm hm; omega⟩
  rw [eq,Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr pos.ne'),(cop.pow_left _).card_divisors_mul]
  rw [Nat.divisors_prime_pow Nat.prime_two, Nat.Prime.divisors hp]
  have big := hp.one_lt
  simp [hp.ne_one.symm]
  omega

private theorem marked_of_size (k p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hk : 2*p-1 ≤ k) :
    ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧ marked p M := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨primeSet p,sunSetIrreducible p hp (hp.odd_of_ne_two hne),primeSet_card hp hne,marked_base hp⟩
  | succ k _ ih =>
    obtain ⟨M,irr,card,mark⟩ := ih
    exact ⟨doubleModuli M,double_irreducible M irr,(card_double M irr.1.1).trans (by rw [card]),marked_double mark⟩

theorem prime_family_lower (k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 2*p-1 ≤ k) : P.card ≤ irreducibleCount k := by
  classical
  have witness (p : P) := marked_of_size k p.val (hP p p.property).1
    (hP p p.property).2.1 (hP p p.property).2.2
  choose S irr size mark using witness
  have bound := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set P)) S
    (fun p _ => (show S p ∈ {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k} from ⟨irr p,size p⟩))
    (fun p _ q _ eq => by
      apply Subtype.ext
      have isMark := ((mark p) p.val (hP p p.property).1 (hP p p.property).2.1).mpr rfl
      rw [eq] at isMark
      exact ((mark q) p.val (hP p p.property).1 (hP p p.property).2.1).mp isMark)
    (irreducible_finite k)
  simpa [irreducibleCount] using bound

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration
open Filter

theorem primeCounting_lower (k : ℕ) :
    Nat.primeCounting ((k+1)/2) ≤ irreducibleCount k + 1 := by
  let A := (Finset.range ((k+1)/2 + 1)).filter Nat.Prime
  have count : Nat.primeCounting ((k+1)/2) = A.card := by
    simp [A,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  have lower := prime_family_lower k (A.erase 2) (fun p hp => by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hp
    obtain ⟨range,prime⟩ := Finset.mem_filter.mp h
    have small := Finset.mem_range.mp range
    exact ⟨prime,ne,by omega⟩)
  rw [count]
  by_cases mem : 2 ∈ A
  · rw [Finset.card_erase_of_mem mem] at lower
    omega
  · rw [Finset.erase_eq_of_notMem mem] at lower
    omega

theorem irreducibleCount_tendsto : Tendsto irreducibleCount atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tendsto_atTop.mp Nat.tendsto_primeCounting (n+1))
  apply eventually_atTop.mpr
  refine ⟨2*b, fun k hk => ?_⟩
  have large := hb ((k+1)/2) (by omega)
  have bound := primeCounting_lower k
  omega

end Erdos1189.Enumeration

namespace Erdos1189.Enumeration

private theorem square_succ_bound (n : ℕ) (hn : 6 ≤ n) : (n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith [Nat.mul_le_mul hn hn]

/-- An explicit lower bound on the count of irreducible covering sets. -/
theorem count_lower_real (k : ℕ) (hk : 12 ≤ k) :
    ((k:ℝ)*Real.log 2)/(8*Real.log k) ≤ irreducibleCount k := by
  let n := (k+1)/2
  have nLarge : 6 ≤ n := by dsimp [n]; omega
  have nk : n ≤ k := by dsimp [n]; omega
  have kn : k ≤ 2*n := by dsimp [n]; omega
  have ln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have lk : 0 < Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have sublinear : 2 * Real.log ((n:ℝ)+1) ≤ n*Real.log 2 := by
    have est : (((n:ℝ)+1)^2) ≤ (2:ℝ)^n := by exact_mod_cast square_succ_bound n nLarge
    have lh := Real.log_le_log (by positivity) est
    simpa [Real.log_pow] using lh
  have pc := Chebyshev.pi_ge n
  have scaled := (div_le_iff₀ ln).mp pc
  have primeEst : Nat.primeCounting n ≤ irreducibleCount k + 1 := primeCounting_lower k
  have positive : 1 ≤ irreducibleCount k := by
    have pc2 := Nat.monotone_primeCounting (show 3 ≤ n by omega)
    have : Nat.primeCounting 3 = 2 := by decide
    omega
  have double : (Nat.primeCounting n : ℝ) ≤ 2*irreducibleCount k := by
    exact_mod_cast (show Nat.primeCounting n ≤ 2*irreducibleCount k by omega)
  have logle : Real.log (n:ℝ) ≤ Real.log (k:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast nk)
  have prod := calc
    (Nat.primeCounting n:ℝ) * Real.log n ≤ (2*irreducibleCount k : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right double ln.le
    _ ≤ (2*irreducibleCount k : ℝ) * Real.log k := mul_le_mul_of_nonneg_left logle (by positivity)
  have half : (k:ℝ) * Real.log 2 ≤ (2*n:ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast kn) l2.le
  apply (div_le_iff₀ (by positivity : 0 < 8*Real.log k)).mpr
  linarith only [half,prod,sublinear,scaled]

end Erdos1189.Enumeration
