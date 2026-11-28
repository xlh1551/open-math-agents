import TensorUniformThinBorders
import TensorNewGenericAnchors
import ThinSlice8B3Border
import ThinSlice8B4Border
namespace TensorUniformThinBorders
open CriticalTensor TensorFixedSlice Arxiv.«0805.3777» TensorGenericFamilies

theorem eight_border_pair : Pair 5 3 := ⟨ThinSlice8B3.rect,ThinSlice8B4.rect⟩

private theorem eight_at {m : ℕ} (hm : 8≤m)
    (need : ∀ b, b ∈ [8,9,10,14,15,32,33] → b≤m → b%2=m%2 →
      Spans 8 b (b+1) (expected 8 b)) : Spans 8 m (m+1) (expected 8 m) := by
  apply of_earlier_anchors 5 m hm
  intro b hb small par
  have list := (mem_anchorList (a:=5) (K:=137) (m:=b) (by decide) (by decide)).mpr hb
  rw [eight_list] at list
  have lo : 8≤b := by rcases hb with h|h|⟨q,hq,e,_⟩ <;> omega
  exact ⟨need b list small par,at_expected (by decide) eight_border_pair (by omega) (by omega)⟩

private theorem first_six {b : ℕ} (mem : b ∈ [8,9,10,14,15,32]) :
    Spans 8 b (b+1) (expected 8 b) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact TensorModularMinor.EightFast8.spans
  · exact TensorModularMinor.EightFast9.spans
  · exact TensorModularMinor.EightFast10.spans
  · exact TensorModularMinor.EightFast14.spans
  · exact TensorModularMinor.EightFast15.spans
  · exact TensorModularMinor.EightFast32.spans

theorem eight_even_or_small {m : ℕ} (hm : 8≤m) (domain : m%2=0 ∨ m<33)
    {ds : List ℕ} (p : [8,m,m+1].Perm ds) : IsGenericRank ds (expected 8 m) := by
  apply exact_generic_of_anchor (a:=8) (b:=m) (by decide) (by omega) _ p
  apply eight_at hm
  intro b mem small par
  apply first_six
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  omega

theorem eight_all_of_last (seed : Spans 8 33 34 123) {m : ℕ} (hm : 8≤m)
    {ds : List ℕ} (p : [8,m,m+1].Perm ds) : IsGenericRank ds (expected 8 m) := by
  apply exact_generic_of_anchor (a:=8) (b:=m) (by decide) (by omega) _ p
  apply eight_at hm
  intro b mem _ _
  by_cases last : b=33
  · subst b; exact seed
  · apply first_six
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    omega

end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.eight_border_pair
#print axioms TensorUniformThinBorders.eight_even_or_small
#print axioms TensorUniformThinBorders.eight_all_of_last
