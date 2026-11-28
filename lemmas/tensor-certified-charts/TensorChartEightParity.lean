import TensorChartThreshold
import EightFirstParityBounds
import EightVerified15

namespace TensorCertifiedChart
open CriticalTensor TensorFixedSlice

theorem eight_parity_chart (b : ℕ) (hb : 7≤b) :
    chartAt 7 b (expected 8 (b+1) + if (b+1)%2=0 then 3 else 2) := by
  apply (chart_iff_spans_all 7 b _ (by omega)).mpr
  by_cases even : (b+1)%2=0
  · rw [if_pos even]
    exact eight_from_8_gap_3 (b+1) (by omega) even
  · rw [if_neg even]
    exact eight_from_9_gap_2 (b+1) (by omega) (by omega)

theorem eight_chart_middle_15 : chartAt 7 14 52 :=
  (chart_iff_spans_all 7 14 52 (by decide)).mpr TensorModularMinor.EightFast15.spans

#print axioms eight_parity_chart
#print axioms eight_chart_middle_15
end TensorCertifiedChart
