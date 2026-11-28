import TensorThinChartStep
import ThinSlice7B2Border
import ThinSlice7B3Border
import ThinSlice8B3Border
import ThinSlice8B4Border
import ThinSlice9B3Border
import ThinSlice9B4Border
import ThinSlice10B4Border
import ThinSlice10B5Border
import ThinSlice11B4Border
import ThinSlice11B5Border
import ThinSlice12B5Border
import ThinSlice12B6Border
namespace TensorUniformThinBorders
open TensorFixedSlice TensorCertifiedChart CriticalTensor

theorem pair_in_range (n : ℕ) (lo : 7≤n) (hi : n≤12) :
    ∃ b, b≤n ∧ n-3≤2*b ∧ Pair (n-3) b := by
  interval_cases n
  · exact ⟨2,by decide,by decide,ThinSlice7B2.rect,ThinSlice7B3.rect⟩
  · exact ⟨3,by decide,by decide,ThinSlice8B3.rect,ThinSlice8B4.rect⟩
  · exact ⟨3,by decide,by decide,ThinSlice9B3.rect,ThinSlice9B4.rect⟩
  · exact ⟨4,by decide,by decide,ThinSlice10B4.rect,ThinSlice10B5.rect⟩
  · exact ⟨4,by decide,by decide,ThinSlice11B4.rect,ThinSlice11B5.rect⟩
  · exact ⟨5,by decide,by decide,ThinSlice12B5.rect,ThinSlice12B6.rect⟩

/-- The H2 growth implication of the merged reduction on the entire
infinite range with slice count between seven and twelve, inclusive. -/
theorem chart_growth_seven_to_twelve (n m : ℕ) (lo : 7≤n) (hi : n≤12) (hm : n≤m)
    (jump : expected n (m+2)=expected n m+n) :
    chartAt (n-1) (m-1) (expected n m) → chartAt (n-1) ((m+2)-1) (expected n (m+2)) := by
  obtain ⟨b,hb,hab,pair⟩ := pair_in_range n lo hi
  have eq : n-3+3=n := by omega
  have step := regular_chart_growth (a:=n-3) (m:=m) (by omega) hab pair (by omega)
    (by omega) (by simpa only [eq] using jump)
  simpa only [eq,show n-3+2=n-1 by omega,show m+1=m+2-1 by omega] using step

end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.pair_in_range
#print axioms TensorUniformThinBorders.chart_growth_seven_to_twelve
