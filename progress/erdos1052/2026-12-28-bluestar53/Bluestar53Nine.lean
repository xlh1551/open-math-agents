import Bluestar53Exclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- Once the total is at most nine, at most four indices lie outside
the five dyadic ones. The mixed-divisor argument now applies to every index. -/
theorem bst_all (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (antOther n S).card + 5 = (acnPairs n S).card ∧
      ∀ z ∈ acnPairs n S, antQualifies S z := by
  obtain ⟨five,sub,qual⟩ := ant_five D large cost at60
  have bound := bst_bound D large cost at60 bst_test
  rw [←ant_card D] at bound
  have enough : 5 ≤ (acnPairs n S).card := five.symm.le.trans (card_le_card sub)
  have rest : antOther n S ⊆ acnPairs n S \ antDyads n S := filter_subset _ _
  have upper := card_le_card rest
  rw [card_sdiff_of_subset sub,five] at upper
  have cover := bst_cover D large cost at60 bst_test (by omega)
  constructor
  · have lower := (card_le_card cover).trans (card_union_le _ _)
    omega
  intro z zm
  rcases mem_union.mp (cover zm) with m | m
  · exact qual z m
  exact (mem_filter.mp m).2

#print axioms bst_all

/-- In the equality case all nine indices need an extra witness.
The two cardinality bounds count overlap in different ways. -/
theorem bst_nine (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (nine : (acnPairs n S).card = 9) :
    (antOther n S).card = 4 ∧ 18 ≤ (angHigh n S ∪ adoRoots n S).card ∧
      27 ≤ (adoRoots n S).card + (angHigh n S).card := by
  obtain ⟨extras,qual⟩ := bst_all D large cost at60
  obtain ⟨together,separate⟩ :=
    bst_union D large cost at60 nine.ge (Finset.Subset.refl _) qual
  omega

#print axioms bst_nine

end FiveSeedForest
