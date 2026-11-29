import NineEightSeeds
import NineOdd51Rank
import NineEven104Rank

namespace NineCompactRank
open FriedlandRegularGrowth FriedlandRegularGrowth.CriticalTensor FriedlandRegularGrowth.TensorFixedSlice
open Arxiv.«0805.3777»
theorem nine_family (m : ℕ) (hm : 9≤m) {ds : List ℕ} (fmt : [9,m,m+1].Perm ds) :
    IsGenericRank ds (expected 9 m) :=
  all_nine_ranks (all_anchors_of_two TensorModularMinor.NineOddAnchorFast51.spans anchor_104) m hm fmt

theorem nine_registered (m : ℕ) (hm : 9≤m) (upper : m≤9+(9-3)*(9-1)*9+1)
    (critical : m=9 ∨ m=9+1 ∨ expected 9 m < expected 9 (m-2)+9) :
    TensorThinTarget.registeredChart 9 m :=
  nine_registered_seeds (all_anchors_of_two TensorModularMinor.NineOddAnchorFast51.spans anchor_104)
    m hm upper critical
end NineCompactRank
#print axioms NineCompactRank.nine_family
#print axioms NineCompactRank.nine_registered
