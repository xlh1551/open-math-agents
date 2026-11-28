import TensorSixWideFamilies
import RectSixB6C9Seed
import RectSixB7C10Seed
import RectSixB7C10Border
import RectSixB8C11Seed
import RectSixB8C11Border
namespace TensorSixRectangularFamilies
open Arxiv.«0805.3777»
theorem six_gap_three_exact (m : ℕ) (hm : 6≤m) {ds : List ℕ} (p : [6,m,m+3].Perm ds) :
    IsGenericRank ds (if m=6 then 18 else 3*m-1) :=
  gap_three_of_anchors
    RectSixB6C9.spans
    ⟨RectSixB7C10.spans,RectSixB7C10.rect⟩
    ⟨RectSixB8C11.spans,RectSixB8C11.rect⟩
    hm p
end TensorSixRectangularFamilies
#print axioms TensorSixRectangularFamilies.six_gap_three_exact
