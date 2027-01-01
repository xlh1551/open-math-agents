import Bluestar53Range

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s d u k l : ℕ} {S : Finset ℕ}

/-- The multiplicity of a nonzero divisor is bounded by the multiplicity
of the whole number and dominates its own number of prime divisors. -/
theorem bst_mass (nz : u ≠ 0) (dv : d ∣ u) :
    d.primeFactors.card ≤ bgnMass d ∧ bgnMass d ≤ bgnMass u := by
  have dn := ne_zero_of_dvd_ne_zero nz dv
  have le := (Nat.factorization_le_iff_dvd dn nz).mpr dv
  constructor
  · have low : (∑ _p ∈ d.primeFactors, 1) ≤ bgnMass d := by
      apply sum_le_sum
      intro p pm
      exact (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd dn
        (Nat.dvd_of_mem_primeFactors pm)
    simpa using low
  calc
    bgnMass d ≤ ∑ p ∈ d.primeFactors, u.factorization p :=
      sum_le_sum fun p _ => le p
    _ ≤ bgnMass u := sum_le_sum_of_subset (Nat.primeFactors_mono dv nz)

#print axioms bst_mass

/-- All products of two distinct primes count, even when the product
is the entire odd part. -/
theorem bst_pair (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bstTest) (sm : s ∈ S) (pk : k.Prime) (pl : l.Prime) (lt : k < l)
    (dv : k*l ∣ bgnOdd n s) : axpPair n s (k*l) ∈ antOther n S := by
  simpa only [pow_one] using bst_mixed (i := 1) D large cost at60 test sm pk pl
    lt.ne (Or.inl ⟨rfl,lt⟩) (by rwa [pow_one])

#print axioms bst_pair

/-- Fix one prime k of a divisor d. Two other primes would force
three prime-power places and two distinct mixed places. -/
theorem bst_support (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bstTest) (sm : s ∈ S) (few : (antOther n S).card ≤ 4)
    (dv : d ∣ bgnOdd n s) (ne : d ≠ 1) :
    (d.primeFactors.erase d.minFac).card ≤ 1 ∧
      ((d.primeFactors.erase d.minFac).Nonempty → bgnMass d ≤ 3) := by
  have pk := Nat.minFac_prime ne
  have km : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pk,Nat.minFac_dvd d,ne_zero_of_dvd_ne_zero (bgn_nonzero D sm) dv⟩
  have extra (l : ℕ) (lm : l ∈ d.primeFactors.erase d.minFac) :
      l.Prime ∧ d.minFac ≠ l ∧ axpPair n s (d.minFac*l) ∈ antOther n S := by
    obtain ⟨diff,m⟩ := mem_erase.mp lm
    have pl := Nat.prime_of_mem_primeFactors m
    have ld := Nat.dvd_of_mem_primeFactors m
    have lt := Nat.lt_of_le_of_ne (Nat.minFac_le_of_dvd pl.two_le ld) diff.symm
    have pair := Nat.Prime.dvd_mul_of_dvd_ne diff.symm pk pl (Nat.minFac_dvd d) ld
    exact ⟨pl,diff.symm,bst_pair D large cost at60 test sm pk pl lt (pair.trans dv)⟩
  obtain ⟨low,cap⟩ := bst_mass (bgn_nonzero D sm) dv
  constructor
  · apply card_le_one.mpr
    intro l lm h hm
    by_contra diff
    obtain ⟨pl,neq,ml⟩ := extra l lm
    obtain ⟨ph,other,mh⟩ := extra h hm
    have distinct : d.minFac*l ≠ d.minFac*h :=
      fun eq => diff (Nat.eq_of_mul_eq_mul_left pk.pos eq)
    have count := bfl_mass_add_two D large cost at60 sm few pk pl neq ml pk ph other mh distinct
    have erase := card_erase_add_one km
    have only : (d.primeFactors.erase d.minFac).card ≤ 1 := by omega
    exact diff (card_le_one_iff.mp only lm hm)
  rintro ⟨l,lm⟩
  obtain ⟨pl,neq,ml⟩ := extra l lm
  have count := bfl_mass_add_one D large cost at60 sm few pk pl neq ml
  omega

#print axioms bst_support

/-- With four extra places, every nonunit divisor is a prime power,
a product of two primes, or such a product with one factor repeated. -/
theorem bst_divisor (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bstTest) (sm : s ∈ S) (few : (antOther n S).card ≤ 4)
    (dv : d ∣ bgnOdd n s) (ne : d ≠ 1) :
    axpPair n s d ∈ antOther n S := by
  have dn := ne_zero_of_dvd_ne_zero (bgn_nonzero D sm) dv
  have pk := Nat.minFac_prime ne
  have km : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨pk,Nat.minFac_dvd d,dn⟩
  have kp := pk.factorization_pos_of_dvd dn (Nat.minFac_dvd d)
  have decomp := (insert_erase km).symm
  have build := Nat.prod_primeFactors_pow_factorization dn
  obtain ⟨support,second⟩ := bst_support D large cost at60 test sm few dv ne
  by_cases empty : d.primeFactors.erase d.minFac = ∅
  · have mass : bgnMass d ≤ 4 := (bst_mass (bgn_nonzero D sm) dv).2.trans
      (((single_le_sum (f := fun t => bgnMass (bgnOdd n t))
        (fun _ _ => Nat.zero_le _) sm).trans (bgn_mass D large cost at60 few)).trans few)
    rw [empty,insert_empty_eq] at decomp
    rw [decomp,prod_singleton] at build
    rw [bgnMass,decomp,sum_singleton] at mass
    obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    rw [eq] at build
    rw [build] at dv ⊢
    exact axj_power D large cost at60 sm pk dv (by omega)
  have nonempty := nonempty_iff_ne_empty.mpr empty
  have mass := second nonempty
  obtain ⟨l,single⟩ := card_eq_one.mp (Nat.le_antisymm support (card_pos.mpr nonempty))
  have lm : l ∈ d.primeFactors.erase d.minFac := by rw [single]; exact mem_singleton_self _
  obtain ⟨diff,mem⟩ := mem_erase.mp lm
  have pl := Nat.prime_of_mem_primeFactors mem
  have ld := Nat.dvd_of_mem_primeFactors mem
  have lp := pl.factorization_pos_of_dvd dn ld
  have lt := Nat.lt_of_le_of_ne (Nat.minFac_le_of_dvd pl.two_le ld) diff.symm
  have miss : d.minFac ∉ ({l} : Finset ℕ) := fun hit => diff (mem_singleton.mp hit).symm
  rw [single] at decomp
  rw [decomp,prod_insert miss,prod_singleton] at build
  rw [bgnMass,decomp,sum_insert miss,sum_singleton] at mass
  have cases' : (d.factorization d.minFac = 1 ∧ d.factorization l = 1) ∨
      (d.factorization d.minFac = 2 ∧ d.factorization l = 1) ∨
      (d.factorization d.minFac = 1 ∧ d.factorization l = 2) := by omega
  rcases cases' with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · rw [a,b,pow_one,pow_one] at build
    rw [build] at dv ⊢
    exact bst_pair D large cost at60 test sm pk pl lt dv
  · rw [a,b,pow_one] at build
    rw [build] at dv ⊢
    exact bst_mixed D large cost at60 test sm pk pl diff.symm (Or.inr rfl) dv
  rw [a,b,pow_one,mul_comm] at build
  rw [build] at dv ⊢
  exact bst_mixed D large cost at60 test sm pl pk diff (Or.inr rfl) dv

#print axioms bst_divisor

end FiveSeedForest
