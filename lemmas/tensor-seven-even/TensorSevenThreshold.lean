import TensorSevenGrowth

namespace TensorSevenGrowth
open CriticalTensor

/-- The lower bound follows by removing two scalar redundancies at each point.
Any witness attaining the count therefore gives the exact threshold. -/
theorem threshold_of_hit {m r : ℕ} (hm : 7≤m)
    (hit : Spans 7 m (m+1) (7*m*(m+1) ⌈/⌉ (2*m+6))) :
    Spans 7 m (m+1) r ↔ 7*m*(m+1) ⌈/⌉ (2*m+6) ≤ r := by
  constructor
  · intro sp
    obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
    apply (ceilDiv_le_iff_le_mul (by omega : 0<2*(b+1)+6)).mpr
    calc
      7*(b+1)*(b+1+1) ≤ r*(6+b+(b+1+1)) := TensorSixGrowth.necessary (a:=6) (b:=b) sp
      _ = (2*(b+1)+6)*r := by ring
  · intro h
    exact TensorSixGrowth.spans_mono h hit

/-- The four smaller seeds cover all even sizes and every odd size below 39. -/
theorem early_or_even
    (s7 : Spans 7 7 8 20) (b7 : RectBorder 7 7 8 2 20 7)
    (s8 : Spans 7 8 9 23) (b8 : RectBorder 7 8 9 2 23 7)
    (s11 : Spans 7 11 12 33) (b11 : RectBorder 7 11 12 2 33 7)
    (s18 : Spans 7 18 19 57) (b18 : RectBorder 7 18 19 2 57 7)
    (m : ℕ) (hm : 7≤m) (range : m%2=0 ∨ m<39) :
    Spans 7 m (m+1) (7*m*(m+1) ⌈/⌉ (2*m+6)) := by
  have cross := cross_width_two 7 (by decide)
  by_cases odd : m%2=1
  · by_cases small : m<11
    · obtain ⟨t,rfl⟩ : ∃ t, m=7+2*t := ⟨(m-7)/2,by omega⟩
      rw [from7 t (by omega)]
      convert grow_rect 7 7 8 2 20 7 t s7 b7 cross using 1 <;> omega
    · obtain ⟨t,rfl⟩ : ∃ t, m=11+2*t := ⟨(m-11)/2,by omega⟩
      rw [from11 t (by omega)]
      convert grow_rect 7 11 12 2 33 7 t s11 b11 cross using 1 <;> omega
  · by_cases small : m<18
    · obtain ⟨t,rfl⟩ : ∃ t, m=8+2*t := ⟨(m-8)/2,by omega⟩
      rw [from8 t (by omega)]
      convert grow_rect 7 8 9 2 23 7 t s8 b8 cross using 1 <;> omega
    · obtain ⟨t,rfl⟩ : ∃ t, m=18+2*t := ⟨(m-18)/2,by omega⟩
      rw [from18]
      convert grow_rect 7 18 19 2 57 7 t s18 b18 cross using 1 <;> omega

#print axioms threshold_of_hit
#print axioms early_or_even
end TensorSevenGrowth
