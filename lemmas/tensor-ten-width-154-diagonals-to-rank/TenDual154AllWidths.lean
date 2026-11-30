import TenDual154WidthBridge
import TenOddWidths
namespace TenDual154
open FriedlandRegularGrowth FriedlandRegularGrowth.TensorFixedSlice Arxiv.«0805.3777»
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
/-- The only remaining input for all ten-slice widths is the list of diagonal injections. -/
theorem all_ten_of_diagonals (dir : ∀g,BlockP g→X×Z)
    (checked : ∀g,Function.Injective ((blockRestriction g).comp (projectedParameters g (dir g))))
    (m : ℕ) (hm : 10≤m) {ds : List ℕ} (fmt : [10,m,m+1].Perm ds) :
    IsGenericRank ds (expected 10 m) :=
  TenFinalParity.ten_all TenCompact153.spans (width_anchor_of_diagonals dir checked) m hm fmt
end TenDual154
#print axioms TenDual154.all_ten_of_diagonals
