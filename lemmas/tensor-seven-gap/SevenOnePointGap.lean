import SevenEvenAndSmall

namespace TensorSevenGrowth
open CriticalTensor

/-- All unresolved odd sizes are within one point of the dimension lower bound.
The m=11 seed and its checked border propagate to each of them. -/
theorem odd_tail_plus_one (m : ℕ) (hlarge : 39≤m) (hodd : m%2=1) :
    Spans 7 m (m+1) ((7*m*(m+1) ⌈/⌉ (2*m+6))+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, m=39+2*t := ⟨(m-39)/2,by omega⟩
  rw [from39]
  have h := grow_rect 7 11 12 2 33 7 (14+t) TensorModularMinor.SevenFast11.spans
    TensorFixedBorder.SevenData11.rect (cross_width_two 7 (by decide))
  convert h using 1 <;> omega

/-- For every seven-slice format, the sharp count or one extra point suffices. -/
theorem all_sizes_plus_one (m : ℕ) (hm : 7≤m) :
    Spans 7 m (m+1) ((7*m*(m+1) ⌈/⌉ (2*m+6))+1) := by
  by_cases early : m%2=0 ∨ m<39
  · exact TensorSixGrowth.spans_mono (Nat.le_succ _) (even_and_small m hm early)
  · exact odd_tail_plus_one m (by omega) (by omega)

#print axioms odd_tail_plus_one
#print axioms all_sizes_plus_one
end TensorSevenGrowth
