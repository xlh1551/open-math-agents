import TensorFixedSliceAnchors

namespace TensorFixedSlice
open CriticalTensor

def isAnchor (a m : ℕ) : Bool :=
  decide (m=a+3 ∨ m=a+4 ∨
    (a+5≤m ∧ expected (a+3) m < expected (a+3) (m-2)+(a+3)))

theorem isAnchor_iff (a m : ℕ) : isAnchor a m = true ↔ Anchor a m := by
  unfold isAnchor Anchor
  rw [decide_eq_true_eq]
  constructor
  · rintro (h|h|⟨h,s⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨m-2,by omega,by omega,s⟩)
  · rintro (h|h|⟨p,h,rfl,s⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨by omega,by simpa using s⟩)

def anchorList (a K : ℕ) := (List.range (K+2)).filter (isAnchor a)

theorem mem_anchorList {a K m : ℕ} (start : a+3≤K)
    (cut : a*(a+2)*(a+3) ≤ 2*K+(a+3)-1) :
    m ∈ anchorList a K ↔ Anchor a m := by
  simp only [anchorList,List.mem_filter,List.mem_range,isAnchor_iff]
  exact ⟨And.right,fun h => ⟨by have := anchor_cutoff a K m start cut h; omega,h⟩⟩

/-- Eight slices require exactly seven seed and border pairs under width-two growth. -/
theorem eight_list : anchorList 5 137 = [8,9,10,14,15,32,33] := by decide +kernel

theorem eight_of_seeds
    (cert : ∀ b ∈ [8,9,10,14,15,32,33],
      Spans 8 b (b+1) (expected 8 b) ∧ RectBorder 8 b (b+1) 2 (expected 8 b) 8)
    (m : ℕ) (hm : 8≤m) : Spans 8 m (m+1) (expected 8 m) := by
  apply of_anchors 5 _ m hm
  intro b hb
  apply cert
  rw [← eight_list]
  exact (mem_anchorList (by decide) (by decide)).mpr hb

theorem nine_list : anchorList 6 212 = [9,10,11,12,15,18,23,32,51,104] := by decide +kernel

#print axioms mem_anchorList
#print axioms eight_list
#print axioms eight_of_seeds
#print axioms nine_list
end TensorFixedSlice
