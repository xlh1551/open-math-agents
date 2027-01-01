import Bluestar53Spare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Five extra indices beyond the dyadic ones would require at least twelve
high primes and twenty members of the union. -/
theorem bst_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 10 ≤ (acnPairs n S).card) : (antOther n S).card ≤ 4 := by
  by_contra! excess
  obtain ⟨five,sub,qual⟩ := ant_five D large cost at60
  have rest : antOther n S ⊆ acnPairs n S := (filter_subset _ _).trans sdiff_subset
  have dis : Disjoint (antDyads n S) (antOther n S) :=
    disjoint_left.mpr fun _ m h => (mem_sdiff.mp (mem_filter.mp h).1).2 m
  have good : ∀ z ∈ antDyads n S ∪ antOther n S, antQualifies S z := by
    intro z zm
    rcases mem_union.mp zm with m | h
    · exact qual z m
    exact (mem_filter.mp h).2
  obtain ⟨combined,separate⟩ :=
    bst_union D large cost at60 ((by decide : 9 ≤ 10).trans many) (union_subset sub rest) good
  rw [card_union_of_disjoint dis,five] at combined separate
  have roots : (adoRoots n S).card ≤ 18 := amr_roots D large cost at60
  have high : 12 ≤ (angHigh n S).card := by omega
  have shared := blb_room D large cost at60 ((by decide : 11 ≤ 12).trans high)
  omega

#print axioms bst_count

end FiveSeedForest
