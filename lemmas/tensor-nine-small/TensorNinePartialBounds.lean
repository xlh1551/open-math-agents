import TensorEightCertificates

namespace TensorFixedSlice
open CriticalTensor

/-- To settle one size, only earlier anchors on the same parity matter. -/
theorem of_earlier_anchors (a m : ℕ) (hm : a+3≤m)
    (cert : ∀ b, Anchor a b → b≤m → b%2=m%2 →
      Spans (a+3) b (b+1) (expected (a+3) b) ∧
      RectBorder (a+3) b (b+1) 2 (expected (a+3) b) (a+3)) :
    Spans (a+3) m (m+1) (expected (a+3) m) := by
  obtain ⟨b,t,hb,em,er⟩ := last_anchor a m hm
  obtain ⟨seed,border⟩ := cert b hb (by omega) (by omega)
  have sp := grow_rect (a+3) b (b+1) 2 (expected (a+3) b) (a+3) t seed border
    (cross_width_two (a+3) (by omega))
  rw [er,em,show b+2*t+1=b+1+2*t by omega]
  exact sp

def nineSmallCertificates : Prop := ∀ b ∈ [9,10,11,12,15,18],
    Spans 9 b (b+1) (expected 9 b) ∧ RectBorder 9 b (b+1) 2 (expected 9 b) 9

theorem nine_small_exact (cert : nineSmallCertificates) (m r : ℕ) (hm : 9≤m)
    (range : m<23 ∨ (m%2=0 ∧ m<32)) :
    Spans 9 m (m+1) r ↔ expected 9 m ≤ r := by
  apply exact_of_witness (by decide) (by omega)
  apply of_earlier_anchors 6 m hm
  intro b hb le par
  apply cert b
  have list := (mem_anchorList (a:=6) (K:=212) (m:=b) (by decide) (by decide)).mpr hb
  rw [nine_list] at list
  simp only [List.mem_cons,List.not_mem_nil,or_false] at list ⊢
  omega

/-- The six small anchor pairs suffice for a uniform error of at most two
points throughout the nine-slice family. -/
theorem nine_small_two_extra (cert : nineSmallCertificates) (m : ℕ) (hm : 9≤m) :
    Spans 9 m (m+1) (expected 9 m+2) := by
  by_cases early : m<23 ∨ (m%2=0 ∧ m<32)
  · exact (nine_small_exact cert m _ hm early).mpr (by omega)
  by_cases even : m%2=0
  · obtain ⟨t,rfl⟩ : ∃ t, m=18+2*t := ⟨(m-18)/2,by omega⟩
    obtain ⟨s,b⟩ := cert 18 (by decide)
    have off : expected 9 18-baseline 6 18=2 := by decide
    exact off ▸ bounded_from_seed 6 18 t (by decide) s b
  · obtain ⟨t,rfl⟩ : ∃ t, m=15+2*t := ⟨(m-15)/2,by omega⟩
    obtain ⟨s,b⟩ := cert 15 (by decide)
    have off : expected 9 15-baseline 6 15=2 := by decide
    exact off ▸ bounded_from_seed 6 15 t (by decide) s b

#print axioms of_earlier_anchors
#print axioms nine_small_exact
#print axioms nine_small_two_extra
end TensorFixedSlice
