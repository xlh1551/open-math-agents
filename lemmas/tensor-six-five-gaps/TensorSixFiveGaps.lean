import RectSixSquareGeneric
import RectSixGapGeneric
import RectSixGapThreeGeneric
import RectSixGapFourGeneric

namespace TensorSixRectangularFamilies
open Arxiv.«0805.3777» TensorNearbyFormats TensorFixedSlice

/-- For six slices, every gap from zero through four attains the dimension
count at every middle size at least six, in any ordering of the axes. -/
theorem five_gaps {m d : ℕ} (hm : 6≤m) (hd : d≤4) {ds : List ℕ}
    (p : [6,m,m+d].Perm ds) : IsGenericRank ds (count 6 m (m+d)) := by
  interval_cases d
  · simpa only [Nat.add_zero, count_square hm] using six_square_exact m hm p
  · have eq : count 6 m (m+1)=expected 6 m := by
      unfold count expected
      rw [show 6+m+(m+1)-2=2*m+6-1 by omega]
    rw [eq]
    exact TensorGenericFamilies.six hm p
  · rw [count_gap_two hm]
    exact six_gap_exact m hm p
  · rw [count_gap_three hm]
    exact six_gap_three_exact m hm p
  · rw [count_gap_four]
    exact six_gap_four_exact m hm p
end TensorSixRectangularFamilies
#print axioms TensorSixRectangularFamilies.five_gaps
