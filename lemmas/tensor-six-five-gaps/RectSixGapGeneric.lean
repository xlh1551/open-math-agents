import TensorSixRectangularFamilies
import RectSixB6C8Seed
import RectSixB6C8Border
import RectSixB7C9Seed
import RectSixB7C9Border
namespace TensorSixRectangularFamilies
open Arxiv.«0805.3777»
theorem six_gap_exact (m : ℕ) (hm : 6≤m) {ds : List ℕ} (p : [6,m,m+2].Perm ds) :
    IsGenericRank ds (3*m-2) :=
  gap_two_of_anchors
    ⟨RectSixB6C8.spans,RectSixB6C8.rect⟩
    ⟨RectSixB7C9.spans,RectSixB7C9.rect⟩
    hm p
end TensorSixRectangularFamilies
#print axioms TensorSixRectangularFamilies.six_gap_exact
