import Bellflower53Count

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n s u : ℕ} {S : Finset ℕ}

/-- For mass at most two the old power-of-two estimate suffices. -/
theorem bfl_small (nz : u ≠ 0) (low : bgnMass u ≤ 2) :
    3*u.divisors.card ≤ 3+5*bgnMass u := by
  apply (Nat.mul_le_mul_left 3 (bgn_divisors nz)).trans
  interval_cases bgnMass u <;> decide

#print axioms bfl_small

theorem bfl_three {a b : ℕ} (total : a+b = 3) : (a+1)*(b+1) ≤ 6 := by
  have cap : a ≤ 3 := by omega
  interval_cases a <;> omega

#print axioms bfl_three

/-- Above mass two, only a single prime or two primes of total
multiplicity three can remain after counting the semiprimes. -/
theorem bfl_large (nz : u ≠ 0) (many : 3 ≤ bgnMass u)
    (few : (u.primeFactors.erase u.minFac).card ≤ 1)
    (second : (u.primeFactors.erase u.minFac).Nonempty → bgnMass u ≤ 3) :
    3*u.divisors.card ≤ 3+5*bgnMass u := by
  have ne : u ≠ 1 := by
    intro one
    rw [one,bgnMass,Nat.primeFactors_one,sum_empty] at many
    omega
  have km : u.minFac ∈ u.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ne,Nat.minFac_dvd u,nz⟩
  have decomp := (insert_erase km).symm
  by_cases empty : u.primeFactors.erase u.minFac = ∅
  · rw [empty,insert_empty_eq] at decomp
    rw [Nat.card_divisors nz,bgnMass,decomp,prod_singleton,sum_singleton]
    omega
  have somePrime := nonempty_iff_ne_empty.mpr empty
  have one := Nat.le_antisymm few (card_pos.mpr somePrime)
  obtain ⟨l,single⟩ := card_eq_one.mp one
  have lm : l ∈ u.primeFactors.erase u.minFac := by rw [single]; exact mem_singleton_self _
  have miss : u.minFac ∉ ({l} : Finset ℕ) :=
    fun hit => (mem_erase.mp lm).1 (mem_singleton.mp hit).symm
  have degree := Nat.le_antisymm (second somePrime) many
  rw [single] at decomp
  rw [degree,Nat.card_divisors nz,decomp,prod_insert miss,prod_singleton]
  rw [bgnMass,decomp,sum_insert miss,sum_singleton] at degree
  exact Nat.mul_le_mul_left 3 (bfl_three degree)

#print axioms bfl_large

/-- Pair the least prime with each other prime. Two such products
would force at least five extra indices. Even one rules out mass four. -/
theorem bfl_local (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bflTest) (sm : s ∈ S) (few : (antOther n S).card ≤ 4) :
    3*(bgnOdd n s).divisors.card ≤ 3+5*bgnMass (bgnOdd n s) := by
  by_cases low : bgnMass (bgnOdd n s) ≤ 2
  · exact bfl_small (bgn_nonzero D sm) low
  have many : 3 ≤ bgnMass (bgnOdd n s) := by omega
  let u := bgnOdd n s
  have extra (l : ℕ) (lm : l ∈ u.primeFactors.erase u.minFac) :
      u.minFac.Prime ∧ l.Prime ∧ u.minFac ≠ l ∧
        axpPair n s (u.minFac*l) ∈ antOther n S := by
    obtain ⟨pk,pl,lt,dv,cap⟩ := bfl_minimum many lm
    exact ⟨pk,pl,lt.ne,bfl_pair D large cost at60 test sm pk pl lt dv cap⟩
  refine bfl_large (bgn_nonzero D sm) many ?_ ?_
  · apply card_le_one.mpr
    intro l lm h hm
    by_contra diff
    obtain ⟨pk,pl,ne,ml⟩ := extra l lm
    obtain ⟨_,ph,other,mh⟩ := extra h hm
    have distinct : u.minFac*l ≠ u.minFac*h :=
      fun eq => diff (Nat.eq_of_mul_eq_mul_left pk.pos eq)
    have count := bfl_mass_add_two D large cost at60 sm few pk pl ne ml pk ph other mh distinct
    omega
  rintro ⟨l,lm⟩
  obtain ⟨pk,pl,ne,ml⟩ := extra l lm
  have count := bfl_mass_add_one D large cost at60 sm few pk pl ne ml
  omega

#print axioms bfl_local

/-- At twelve or more indices there are at most four extra indices.
Summing the local estimates would then give three times the count at most 35. -/
theorem bfl_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (test : bflTest) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 11 := by
  rw [←ant_card D]
  by_contra! many
  obtain ⟨mass,count⟩ := bgn_twelve D large cost at60 many
  have few : (antOther n S).card ≤ 4 := by omega
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  have total : (∑ s ∈ S, 3*(bgnOdd n s).divisors.card) ≤
      ∑ s ∈ S, (3+5*bgnMass (bgnOdd n s)) :=
    sum_le_sum fun _ sm => bfl_local D large cost at60 test sm few
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,five,←mul_sum] at total
  rw [ant_card D] at many
  change 11 < ∑ s ∈ S, (bgnOdd n s).divisors.card at many
  omega

#print axioms bfl_bound

end FiveSeedForest
