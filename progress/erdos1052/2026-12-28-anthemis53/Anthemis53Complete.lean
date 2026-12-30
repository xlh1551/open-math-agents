import Anthemis53Dyadic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- The qualifying indices other than the five dyadic ones. -/
noncomputable def antOther (n : ℕ) (S : Finset ℕ) :=
  (acnPairs n S \ antDyads n S).filter (antQualifies S)

/-- Write the index count in terms of the original five exponents. -/
theorem ant_card (D : Data n S) :
    (acnPairs n S).card = ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card := by
  rw [acnPairs,card_sigma]
  exact sum_congr rfl fun s sm => acn_card (acn_base D sm).2

#print axioms ant_card

/-- The five dyadic indices use five of the spare places. -/
theorem ant_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 14 ≤ (acnPairs n S).card) :
    2*(acnPairs n S).card + (antOther n S).card ≤ 30 := by
  obtain ⟨five,sub,qual⟩ := ant_five D large cost at60
  have rest : antOther n S ⊆ acnPairs n S := (filter_subset _ _).trans sdiff_subset
  have dis : Disjoint (antDyads n S) (antOther n S) :=
    disjoint_left.mpr fun _ m h => (mem_sdiff.mp (mem_filter.mp h).1).2 m
  have good : ∀ z ∈ antDyads n S ∪ antOther n S, antQualifies S z := by
    intro z zm
    rcases mem_union.mp zm with m|h
    · exact qual z m
    exact (mem_filter.mp h).2
  have count := ant_double D large cost at60 many (union_subset sub rest) good
  rw [card_union_of_disjoint dis,five] at count
  have left : (adoRoots n S).card ≤ 18 := amr_roots D large cost at60
  have right : (angHigh n S).card ≤ 17 := aem_large D large cost at60
  omega

#print axioms ant_count

/-- A version with no lower bound on the divisor sum. Using at most
three additional indices makes the low-count case automatic. -/
theorem ant_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    2*(∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) +
      min 3 (antOther n S).card ≤ 30 := by
  rw [←ant_card D]
  by_cases many : 14 ≤ (acnPairs n S).card
  · have paid := ant_count D large cost at60 many
    omega
  omega

#print axioms ant_complete

theorem ant_one (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (extra : (antOther n S).Nonempty) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 14 := by
  have pos := card_pos.mpr extra
  have count := ant_complete D large cost at60
  omega

#print axioms ant_one

theorem ant_three (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (extra : 3 ≤ (antOther n S).card) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 13 := by
  have count := ant_complete D large cost at60
  omega

#print axioms ant_three

theorem ant_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 30 < 2*(∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) +
      min 3 (antOther n S).card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 =>
    many.not_ge (ant_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms ant_raise

end FiveSeedForest
