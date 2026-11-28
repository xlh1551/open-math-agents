import TensorSixPropagation
import TensorBorderVerified6
import TensorBorderVerified7
import TensorBorderVerified20
import TensorBorderVerified21

namespace TensorSixGrowth
open CriticalTensor

/-- The expected number of tangent spaces suffices in every consecutive six-slice format. -/
theorem six_consecutive (m : ℕ) (hm : 6≤m) :
    Spans 6 m (m+1) (6*m*(m+1) ⌈/⌉ (2*m+5)) :=
  six_consecutive_of_borders TensorBorder.Data6.rect TensorBorder.Data7.rect
    TensorBorder.Data20.rect TensorBorder.Data21.rect m hm

/-- This count is the minimum: each rank-one point contributes at most 2m+5 dimensions. -/
theorem six_threshold {m r : ℕ} (hm : 6≤m) :
    Spans 6 m (m+1) r ↔ 6*m*(m+1) ⌈/⌉ (2*m+5) ≤ r := by
  constructor
  · intro sp
    obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
    apply (ceilDiv_le_iff_le_mul (by omega : 0<2*(b+1)+5)).mpr
    calc
      6*(b+1)*(b+1+1) ≤ r*(5+b+(b+1+1)) := necessary (a:=5) (b:=b) (c:=b+1+1) sp
      _ = (2*(b+1)+5)*r := by ring
  · intro h
    exact spans_mono h (six_consecutive m hm)

/-- H3 of mattdorman's merged reduction #14831 also follows without its extra rank bound. -/
theorem six_propagation {m r : ℕ} (hm : 6≤m) (sp : Spans 6 m (m+1) r) :
    Spans 6 (m+2) (m+2+1) (r+6) := propagation_of_all six_consecutive hm sp

#print axioms six_consecutive
#print axioms six_threshold
#print axioms six_propagation
end TensorSixGrowth
