import TensorUniformThinBorders
import TensorChartThreshold

namespace TensorUniformThinBorders
open CriticalTensor TensorFixedSlice TensorCertifiedChart

/-- For a fixed slice count, two thin matrices prove the chart propagation
step at every eligible middle dimension. -/
theorem chart_step_of_pair {a b m r : ℕ} (ha : 1≤a) (hb : a≤2*b) (pair : Pair a b)
    (hm : a+3≤m) (lo : b≤m) (hr : baseline a m≤r)
    (chart : chartAt (a+2) (m-1) r) :
    chartAt (a+2) (m+1) (r+(a+3)) := by
  have geo : m-1+2 < (a+2)*(m-1) := by
    have lhs := Nat.mul_le_mul_right (m-1) (show 3≤a+2 by omega)
    omega
  have geo' : m+1+2 < (a+2)*(m+1) := by
    have lhs := Nat.mul_le_mul_right (m+1) (show 3≤a+2 by omega)
    omega
  have sp := (chart_iff_spans_all (a+2) (m-1) r geo).mp chart
  rw [show m-1+1=m by omega,show m-1+2=m+1 by omega] at sp
  have next := propagate hb pair lo hr sp
  apply (chart_iff_spans_all (a+2) (m+1) (r+(a+3)) geo').mpr
  exact next

theorem regular_chart_growth {a b m : ℕ} (ha : 1≤a) (hb : a≤2*b) (pair : Pair a b)
    (hm : a+3≤m) (lo : b≤m)
    (jump : expected (a+3) (m+2)=expected (a+3) m+(a+3)) :
    chartAt (a+2) (m-1) (expected (a+3) m) →
      chartAt (a+2) (m+1) (expected (a+3) (m+2)) := by
  rw [jump]
  exact chart_step_of_pair ha hb pair hm lo (baseline_le a m (by omega))

end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.chart_step_of_pair
#print axioms TensorUniformThinBorders.regular_chart_growth
