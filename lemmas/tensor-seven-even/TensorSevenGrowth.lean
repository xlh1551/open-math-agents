import TensorSixPropagation
namespace TensorSevenGrowth
open CriticalTensor

private theorem count {m q : ℕ} (lo : (2*m+6)*q < 7*m*(m+1))
    (hi : 7*m*(m+1) ≤ (2*m+6)*(q+1)) : 7*m*(m+1) ⌈/⌉ (2*m+6) = q+1 := by
  have pos : 0<2*m+6 := by omega
  apply le_antisymm ((ceilDiv_le_iff_le_mul pos).mpr hi)
  by_contra! h
  exact (not_le_of_gt lo) ((ceilDiv_le_iff_le_mul pos).mp (show 7*m*(m+1) ⌈/⌉ (2*m+6)≤q by omega))

theorem from7 (t : ℕ) (ht : t≤1) : 7*(7+2*t)*(7+2*t+1) ⌈/⌉ (2*(7+2*t)+6) = 20+7*t := by
  have h := count (m:=7+2*t) (q:=19+7*t) (by nlinarith) (by nlinarith)
  omega

theorem from8 (t : ℕ) (ht : t≤4) : 7*(8+2*t)*(8+2*t+1) ⌈/⌉ (2*(8+2*t)+6) = 23+7*t := by
  have h := count (m:=8+2*t) (q:=22+7*t) (by nlinarith) (by nlinarith)
  omega

theorem from11 (t : ℕ) (ht : t≤13) : 7*(11+2*t)*(11+2*t+1) ⌈/⌉ (2*(11+2*t)+6) = 33+7*t := by
  have h := count (m:=11+2*t) (q:=32+7*t) (by nlinarith) (by nlinarith)
  omega

theorem from18 (t : ℕ) : 7*(18+2*t)*(18+2*t+1) ⌈/⌉ (2*(18+2*t)+6) = 57+7*t := by
  have h := count (m:=18+2*t) (q:=56+7*t) (by nlinarith) (by nlinarith)
  omega

theorem from39 (t : ℕ) : 7*(39+2*t)*(39+2*t+1) ⌈/⌉ (2*(39+2*t)+6) = 130+7*t := by
  have h := count (m:=39+2*t) (q:=129+7*t) (by nlinarith) (by nlinarith)
  omega

/-- The five initial sizes are the first sizes in their parity classes at which the
integer ceiling has a new offset. Their border witnesses propagate to every m ≥ 7. -/
theorem seven_of_certificates
    (s7 : Spans 7 7 8 20) (b7 : RectBorder 7 7 8 2 20 7)
    (s8 : Spans 7 8 9 23) (b8 : RectBorder 7 8 9 2 23 7)
    (s11 : Spans 7 11 12 33) (b11 : RectBorder 7 11 12 2 33 7)
    (s18 : Spans 7 18 19 57) (b18 : RectBorder 7 18 19 2 57 7)
    (s39 : Spans 7 39 40 130) (b39 : RectBorder 7 39 40 2 130 7)
    (m : ℕ) (hm : 7≤m) : Spans 7 m (m+1) (7*m*(m+1) ⌈/⌉ (2*m+6)) := by
  have cross := cross_width_two 7 (by decide)
  by_cases odd : m%2=1
  · by_cases first : m<11
    · obtain ⟨t,rfl⟩ : ∃ t, m=7+2*t := ⟨(m-7)/2,by omega⟩
      rw [from7 t (by omega)]
      convert grow_rect 7 7 8 2 20 7 t s7 b7 cross using 1 <;> omega
    · by_cases mid : m<39
      · obtain ⟨t,rfl⟩ : ∃ t, m=11+2*t := ⟨(m-11)/2,by omega⟩
        rw [from11 t (by omega)]
        convert grow_rect 7 11 12 2 33 7 t s11 b11 cross using 1 <;> omega
      · obtain ⟨t,rfl⟩ : ∃ t, m=39+2*t := ⟨(m-39)/2,by omega⟩
        rw [from39]
        convert grow_rect 7 39 40 2 130 7 t s39 b39 cross using 1 <;> omega
  · by_cases first : m<18
    · obtain ⟨t,rfl⟩ : ∃ t, m=8+2*t := ⟨(m-8)/2,by omega⟩
      rw [from8 t (by omega)]
      convert grow_rect 7 8 9 2 23 7 t s8 b8 cross using 1 <;> omega
    · obtain ⟨t,rfl⟩ : ∃ t, m=18+2*t := ⟨(m-18)/2,by omega⟩
      rw [from18]
      convert grow_rect 7 18 19 2 57 7 t s18 b18 cross using 1 <;> omega

#print axioms seven_of_certificates
end TensorSevenGrowth
