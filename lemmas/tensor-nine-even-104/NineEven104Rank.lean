import NineOdd51Propagation
import Nine104MaskGeometry
import NineBlock104Verified
namespace NineCompactRank
open FriedlandRegularGrowth FriedlandRegularGrowth.CriticalTensor
open FriedlandRegularGrowth.TensorFixedSlice Arxiv.«0805.3777»
theorem anchor_104 : Spans 9 104 105 455 :=
  Nine104Masks.anchor_of_masks TensorNineBlock104.word TensorNineBlock104.certificate
theorem even_rank_from_104 (m : ℕ) (lo : 104≤m) (even : m%2=0)
    {ds : List ℕ} (fmt : [9,m,m+1].Perm ds) : IsGenericRank ds (expected 9 m) :=
  even_from_104 anchor_104 m lo even fmt
end NineCompactRank
#print axioms NineCompactRank.anchor_104
#print axioms NineCompactRank.even_rank_from_104
