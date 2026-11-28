import TensorSixWideFamilies
import RectSixB6C10Seed
import RectSixB6C10Border
import RectSixB7C11Seed
import RectSixB7C11Border
namespace TensorSixRectangularFamilies
open Arxiv.«0805.3777»
theorem six_gap_four_exact (m : ℕ) (hm : 6≤m) {ds : List ℕ} (p : [6,m,m+4].Perm ds) :
    IsGenericRank ds (3*m) :=
  gap_four_of_anchors
    ⟨RectSixB6C10.spans,RectSixB6C10.rect⟩
    ⟨RectSixB7C11.spans,RectSixB7C11.rect⟩
    hm p
end TensorSixRectangularFamilies
#print axioms TensorSixRectangularFamilies.six_gap_four_exact
