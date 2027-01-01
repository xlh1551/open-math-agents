import Bluebell53Spare
import Bluebell53Checks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Five dyadic indices use five of the places left by the selected roots. -/
theorem blb_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 11 ≤ (acnPairs n S).card) : (antOther n S).card ≤ 3 := by
  obtain ⟨five,sub,qual⟩ := ant_five D large cost at60
  have rest : antOther n S ⊆ acnPairs n S := (filter_subset _ _).trans sdiff_subset
  have dis : Disjoint (antDyads n S) (antOther n S) :=
    disjoint_left.mpr fun _ m h => (mem_sdiff.mp (mem_filter.mp h).1).2 m
  have good : ∀ z ∈ antDyads n S ∪ antOther n S, antQualifies S z := by
    intro z zm
    rcases mem_union.mp zm with m | h
    · exact qual z m
    exact (mem_filter.mp h).2
  have count := (blb_union D large cost at60 many (union_subset sub rest) good).1
  rw [card_union_of_disjoint dis,five] at count
  have high := many.trans (blb_high D large cost at60)
  have shared := blb_room D large cost at60 high
  omega

#print axioms blb_count

/-- Eleven indices would leave at most three extra places.
The Bellflower local estimates then give at most ten indices. -/
theorem blb_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 10 := by
  rw [←ant_card D]
  by_contra! many
  have count := blb_count D large cost at60 many
  have few : (antOther n S).card ≤ 4 := count.trans (by decide)
  have mass := bgn_mass D large cost at60 few
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  have total : (∑ s ∈ S, 3*(bgnOdd n s).divisors.card) ≤
      ∑ s ∈ S, (3+5*bgnMass (bgnOdd n s)) :=
    sum_le_sum fun _ sm => bfl_local D large cost at60 bfl_test sm few
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,five,←mul_sum] at total
  rw [ant_card D] at many
  change 10 < ∑ s ∈ S, (bgnOdd n s).divisors.card at many
  omega

#print axioms blb_complete

theorem blb_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 10 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => many.not_ge (blb_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms blb_raise

end FiveSeedForest
