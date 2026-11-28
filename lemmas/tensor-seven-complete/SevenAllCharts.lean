import TensorChartThreshold
import SevenAllSizes

namespace TensorCertifiedChart
open CriticalTensor

/-- The exact H4 chart for every seven-slice consecutive format. -/
theorem seven_chart_every_size (b k : ℕ) (hb : 6≤b) :
    chartAt 6 b k ↔ 7*(b+1)*(b+2) ⌈/⌉ (6+b+(b+2)) ≤ k := by
  have th := TensorSevenGrowth.all_sizes_threshold (b+1) k (by omega)
  rw [show 2*(b+1)+6=6+b+(b+2) by omega] at th
  exact (chart_iff_spans_all 6 b k (by omega)).trans th

#print axioms seven_chart_every_size
end TensorCertifiedChart
