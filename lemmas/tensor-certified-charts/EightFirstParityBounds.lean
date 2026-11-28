import TensorEightCertificates
import EightVerified8
import EightBorderVerified8
import EightVerified9
import EightBorderVerified9

namespace TensorFixedSlice
open CriticalTensor

/-- Extending the checked middle size 8 gives at most 3 extra points throughout its parity class. -/
theorem eight_from_8_gap_3 (m : ℕ) (hm : 8≤m) (hp : m%2=0) :
    Spans 8 m (m+1) (expected 8 m+3) := by
  obtain ⟨t,rfl⟩ : ∃ t, m=8+2*t := ⟨(m-8)/2,by omega⟩
  have off : expected 8 8 - baseline 5 8 = 3 := by decide
  have hit := bounded_from_seed 5 8 t (by decide) TensorModularMinor.EightFast8.spans TensorFixedBorder.EightData8.rect
  simpa only [off] using hit

/-- Extending the checked middle size 9 gives at most 2 extra points throughout its parity class. -/
theorem eight_from_9_gap_2 (m : ℕ) (hm : 9≤m) (hp : m%2=1) :
    Spans 8 m (m+1) (expected 8 m+2) := by
  obtain ⟨t,rfl⟩ : ∃ t, m=9+2*t := ⟨(m-9)/2,by omega⟩
  have off : expected 8 9 - baseline 5 9 = 2 := by decide
  have hit := bounded_from_seed 5 9 t (by decide) TensorModularMinor.EightFast9.spans TensorFixedBorder.EightData9.rect
  simpa only [off] using hit


#print axioms eight_from_8_gap_3
#print axioms eight_from_9_gap_2
end TensorFixedSlice
