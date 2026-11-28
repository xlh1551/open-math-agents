import TensorSixRectangularFamilies
import RectSixB6C6Seed
import RectSixB6C6Border
import RectSixB7C7Seed
import RectSixB7C7Border
import RectSixB10C10Seed
import RectSixB10C10Border
import RectSixB11C11Seed
import RectSixB11C11Border
namespace TensorSixRectangularFamilies
open Arxiv.«0805.3777»
theorem six_square_exact (m : ℕ) (hm : 6≤m) {ds : List ℕ} (p : [6,m,m].Perm ds) :
    IsGenericRank ds (if m<10 then 3*m-4 else 3*m-5) :=
  square_of_anchors
    ⟨RectSixB6C6.spans,RectSixB6C6.rect⟩
    ⟨RectSixB7C7.spans,RectSixB7C7.rect⟩
    ⟨RectSixB10C10.spans,RectSixB10C10.rect⟩
    ⟨RectSixB11C11.spans,RectSixB11C11.rect⟩
    hm p
end TensorSixRectangularFamilies
#print axioms TensorSixRectangularFamilies.six_square_exact
