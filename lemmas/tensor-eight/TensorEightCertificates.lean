import TensorFixedSliceExcess

namespace TensorFixedSlice
open CriticalTensor

/-- Once a configuration attains the dimension bound, the least possible
number of points is fixed, for any positive first two dimensions. -/
theorem exact_of_witness {n m r : ℕ} (hn : 0<n) (hm : 0<m)
    (hit : Spans n m (m+1) (expected n m)) :
    Spans n m (m+1) r ↔ expected n m≤r := by
  constructor
  · intro witness
    obtain ⟨a,rfl⟩ : ∃ a, n=a+1 := ⟨n-1,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
    unfold expected
    apply (ceilDiv_le_iff_le_mul (by omega : 0<2*(b+1)+(a+1)-1)).mpr
    have dim := TensorSixGrowth.necessary (a:=a) (b:=b) witness
    rw [show 2*(b+1)+(a+1)-1=a+b+(b+1+1) by omega,Nat.mul_comm _ r]
    exact dim
  · intro h
    exact TensorSixGrowth.spans_mono h hit

/-- Seven explicit pairs of certificates suffice for the sharp threshold at
every eight-slice format with consecutive longer dimensions. -/
theorem eight_exact
    (s8 : Spans 8 8 9 26) (b8 : RectBorder 8 8 9 2 26 8)
    (s9 : Spans 8 9 10 29) (b9 : RectBorder 8 9 10 2 29 8)
    (s10 : Spans 8 10 11 33) (b10 : RectBorder 8 10 11 2 33 8)
    (s14 : Spans 8 14 15 48) (b14 : RectBorder 8 14 15 2 48 8)
    (s15 : Spans 8 15 16 52) (b15 : RectBorder 8 15 16 2 52 8)
    (s32 : Spans 8 32 33 119) (b32 : RectBorder 8 32 33 2 119 8)
    (s33 : Spans 8 33 34 123) (b33 : RectBorder 8 33 34 2 123 8)
    (m r : ℕ) (hm : 8≤m) :
    Spans 8 m (m+1) r ↔ (8*m*(m+1) ⌈/⌉ (2*m+7))≤r := by
  have hit := eight_of_seeds (by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h|h|h|h|h|h|h <;> subst b
    · exact ⟨s8,b8⟩
    · exact ⟨s9,b9⟩
    · exact ⟨s10,b10⟩
    · exact ⟨s14,b14⟩
    · exact ⟨s15,b15⟩
    · exact ⟨s32,b32⟩
    · exact ⟨s33,b33⟩) m hm
  have iff := exact_of_witness (r:=r) (by decide : 0<8) (by omega : 0<m) hit
  simpa only [expected,show 2*m+8-1=2*m+7 by omega] using iff

#print axioms exact_of_witness
#print axioms eight_exact
end TensorFixedSlice
