import TensorGenericAnchorGrowth
import NineVerified9
import NineBorderVerified9
namespace TensorGenericFamilies
open Arxiv.«0805.3777» TensorFixedSlice

/-- Nine-slice odd formats grow by two columns at a cost of nine summands. -/
theorem nine_odd_from_nine (t : ℕ) {ds : List ℕ} (p : [9,9+2*t,10+2*t].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 (9+2*t) ≤ g ∧ g ≤ 32+9*t ∧
      g ≤ expected 9 (9+2*t)+4 := by
  have perm : [6+3,9+2*t,9+2*t+1].Perm ds := by
    simpa only [show 9+2*t+1=10+2*t by omega] using p
  exact generic_from_anchor (a:=6) (b:=9) (by decide) TensorModularMinor.NineFast9.spans
    TensorFixedBorder.NineData9.rect t perm

end TensorGenericFamilies
#print axioms TensorGenericFamilies.nine_odd_from_nine
