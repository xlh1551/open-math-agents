import Astrantia53Reserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- The five dyadic indices use five of the spare places. -/
theorem asr_count (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 12 ≤ (acnPairs n S).card) :
    (acnPairs n S).card + (antOther n S).card ≤ 16 ∧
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
  have count := asr_union D large cost at60 many (union_subset sub rest) good
  rw [card_union_of_disjoint dis,five] at count
  have shared := asr_room D large cost at60
  have left : (adoRoots n S).card ≤ 18 := amr_roots D large cost at60
  have right : (angHigh n S).card ≤ 17 := aem_large D large cost at60
  omega

#print axioms asr_count

/-- The count without a lower bound hypothesis. In the low-count
case one can charge up to five extra indices. -/
theorem asr_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) +
      min 5 (antOther n S).card ≤ 16 := by
  rw [←ant_card D]
  by_cases many : 12 ≤ (acnPairs n S).card
  · have paid := (asr_count D large cost at60 many).1
    omega
  omega

#print axioms asr_complete

theorem asr_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 16 < (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) +
      min 5 (antOther n S).card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => many.not_ge (asr_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms asr_raise

end FiveSeedForest
