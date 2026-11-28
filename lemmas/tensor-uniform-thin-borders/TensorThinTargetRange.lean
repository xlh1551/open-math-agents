import TensorThinRange
import TensorThinTarget
namespace TensorThinTarget
open TensorFixedSlice TensorCertifiedChart TensorUniformThinBorders

theorem registered_growth_through_twelve (n m : ℕ) (lo : 7≤n) (hi : n≤12) (hm : n≤m)
    (jump : expected n (m+2)=expected n m+n) :
    registeredChart n m → registeredChart n (m+2) := by
  rw [identifies_chart n m (by omega),identifies_chart n (m+2) (by omega)]
  exact chart_growth_seven_to_twelve n m lo hi hm jump
end TensorThinTarget
#print axioms TensorThinTarget.registered_growth_through_twelve
