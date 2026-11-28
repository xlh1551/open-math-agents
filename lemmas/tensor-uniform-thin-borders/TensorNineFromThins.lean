import TensorUniformThinBorders
import TensorNewGenericAnchors
import NineVerified9
import ThinSlice9B3Border
import ThinSlice9B4Border

namespace TensorUniformThinBorders
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»

theorem nine_border_pair : Pair 6 3 := ⟨ThinSlice9B3.rect, ThinSlice9B4.rect⟩

theorem nine_uniform_four (m : ℕ) (hm : 9≤m) {ds : List ℕ} (p : [9,m,m+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 m ≤ g ∧ g ≤ expected 9 m + 4 := by
  by_cases h : m%2=0
  · obtain ⟨t,rfl⟩ : ∃ t, m=10+2*t := ⟨(m-10)/2,by omega⟩
    obtain ⟨g,hg,lo,_,hi⟩ := generic_from_anchor (a:=6) (b:=10) (by decide)
      TensorModularMinor.NineFast10.spans
      (at_expected (by decide) nine_border_pair (by decide) (by decide)) t p
    exact ⟨g,hg,lo,hi⟩
  · obtain ⟨t,rfl⟩ : ∃ t, m=9+2*t := ⟨(m-9)/2,by omega⟩
    obtain ⟨g,hg,lo,_,hi⟩ := generic_from_anchor (a:=6) (b:=9) (by decide)
      TensorModularMinor.NineFast9.spans
      (at_expected (by decide) nine_border_pair (by decide) (by decide)) t p
    exact ⟨g,hg,lo,hi⟩

theorem nine_from_six_seed_only
    (seeds : ∀ b, b∈[9,10,11,12,15,18] → Spans 9 b (b+1) (expected 9 b)) :
    nineSmallCertificates := by
  intro b hb
  have lo : 9≤b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega
  exact ⟨seeds b hb, at_expected (by decide) nine_border_pair (by omega) (by omega)⟩

end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.nine_border_pair
#print axioms TensorUniformThinBorders.nine_uniform_four
#print axioms TensorUniformThinBorders.nine_from_six_seed_only
