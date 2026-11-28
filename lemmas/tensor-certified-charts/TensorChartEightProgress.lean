import TensorCertifiedChart
import TensorEightCertificates
import EightVerified8
import EightVerified9
import EightVerified10
import EightVerified14
import EightBorderVerified8

namespace TensorCertifiedChart
open CriticalTensor TensorFixedSlice

/-- The exact registered chart holds at the first four checked eight-slice seeds. -/
theorem eight_first_four (m : ℕ) (h : m=8 ∨ m=9 ∨ m=10 ∨ m=14) :
    chartAt 7 (m-1) (expected 8 m) := by
  rcases h with h|h|h|h <;> subst m
  · exact (spans_iff_chart 7 7 26 (by decide)).mp TensorModularMinor.EightFast8.spans
  · exact (spans_iff_chart 7 8 29 (by decide)).mp TensorModularMinor.EightFast9.spans
  · exact (spans_iff_chart 7 9 33 (by decide)).mp TensorModularMinor.EightFast10.spans
  · exact (spans_iff_chart 7 13 48 (by decide)).mp TensorModularMinor.EightFast14.spans

/-- The first checked border gives a chart for every even middle dimension
eight and above at a cost of at most three points beyond the dimension bound. -/
theorem eight_even_extra (b : ℕ) (hb : 7≤b) (even : (b+1)%2=0) :
    chartAt 7 b (expected 8 (b+1)+3) := by
  have enough := (anchor_capacity 7 b (by decide) hb (by omega)).1
  change b+2 ≤ 8*(b+1)*(b+2) ⌈/⌉ (7+b+(b+2)) at enough
  have eqrank : expected 8 (b+1) = 8*(b+1)*(b+2) ⌈/⌉ (7+b+(b+2)) := by
    unfold expected
    rw [show 2*(b+1)+8-1=7+b+(b+2) by omega]
  have capacity : b+2≤expected 8 (b+1)+3 := by rw [eqrank]; omega
  apply (spans_iff_chart 7 b _ capacity).mp
  have decomp : ∃ t, b+1=8+2*t := ⟨(b-7)/2,by omega⟩
  obtain ⟨t,h⟩ := decomp
  have hit := bounded_from_seed 5 8 t (by decide) TensorModularMinor.EightFast8.spans
    TensorFixedBorder.EightData8.rect
  have off : expected 8 8 - baseline 5 8 = 3 := by decide
  change Spans 8 (b+1) ((b+1)+1) (expected 8 (b+1)+3)
  rw [h]
  simpa only [off] using hit

#print axioms eight_first_four
#print axioms eight_even_extra
end TensorCertifiedChart
