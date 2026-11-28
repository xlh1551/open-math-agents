import TensorEightGenericSharpen
import TensorNinePartialBounds
namespace TensorGenericFamilies
open CriticalTensor TensorFixedSlice TensorRankBand Arxiv.«0805.3777» TensorAxisPermutation

private theorem generic_band_from_seed {a m r : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m)
    (sp : Spans a m (m+1) r) {ds : List ℕ} (p : [a,m,m+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected a m ≤ g ∧ g ≤ r := by
  obtain ⟨g,U,hu,du,hU⟩ := TensorGenericExistence.exists_generic a m (m+1)
  obtain ⟨V,_,dv,hV⟩ := consecutive_band
    (fun {_ _ _ _} x => CriticalReduction.upper_of_witness x) CriticalReduction.lower_of_count ha hm sp
  obtain ⟨T,ht,hT⟩ := dv.inter_open_nonempty U hu du.nonempty
  exact ⟨g,generic_of_perm p ⟨U,hu,du,hU⟩,by simpa [hU T ht] using hV T hT⟩

theorem eight_rank_after_border {b m : ℕ} (anchor : b=14 ∨ b=15)
    (rect : RectBorder 8 b (b+1) 2 (expected 8 b) 8)
    (hm : b ≤ m) (par : m%2=b%2) {ds : List ℕ} (p : [8,m,m+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 8 m ≤ g ∧ g ≤ 4*m-8 ∧ g ≤ expected 8 m+1 := by
  obtain ⟨t,rt⟩ : ∃ t, m=b+2*t := ⟨(m-b)/2,by omega⟩
  have start : Spans 8 b (b+1) (expected 8 b) := by
    rcases anchor with rfl|rfl
    · exact TensorModularMinor.EightFast14.spans
    · exact TensorModularMinor.EightFast15.spans
  have hit := grow_rect 8 b (b+1) 2 (expected 8 b) 8 t start rect (cross_width_two 8 (by decide))
  have off : expected 8 b+8*t=4*m-8 := by
    rcases anchor with rfl|rfl
    · change 48+8*t=4*m-8; omega
    · change 52+8*t=4*m-8; omega
  rw [off, ← rt, show b+1+2*t=m+1 by omega] at hit
  obtain ⟨g,hg,lo,hi⟩ := generic_band_from_seed (by decide) (by omega) hit p
  have hb : baseline 5 m ≤ expected 8 m := baseline_le 5 m (by omega)
  have eq : 4*m-8=baseline 5 m+1 := by
    change 4*m-8=((8*(2*m-5)+1) ⌈/⌉ 4)+1
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  exact ⟨g,hg,lo,hi,by omega⟩

theorem eight_exact_after_border {b m : ℕ} (anchor : b=14 ∨ b=15)
    (rect : RectBorder 8 b (b+1) 2 (expected 8 b) 8)
    (lo : b ≤ m) (hi : m ≤ 31) (par : m%2=b%2)
    {ds : List ℕ} (p : [8,m,m+1].Perm ds) : IsGenericRank ds (expected 8 m) := by
  obtain ⟨g,hg,h₁,h₂,_⟩ := eight_rank_after_border anchor rect lo par p
  have h14 : 14 ≤ m := by omega
  have e : 4*m-8 = expected 8 m := by interval_cases m <;> decide
  have eq : g = expected 8 m := by omega
  rwa [eq] at hg

theorem nine_range_of_six (cert : nineSmallCertificates) (m : ℕ) (hm : 9 ≤ m) {ds : List ℕ}
    (p : [9,m,m+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 m ≤ g ∧ g ≤ expected 9 m+2 :=
  generic_band_from_seed (by decide) (by omega) (nine_small_two_extra cert m hm) p

theorem nine_exact_of_six (cert : nineSmallCertificates) (m : ℕ) (hm : 9 ≤ m)
    (h : m<23 ∨ m%2=0 ∧ m<32) {ds : List ℕ} (p : [9,m,m+1].Perm ds) :
    IsGenericRank ds (expected 9 m) := by
  have sp := (nine_small_exact cert m _ hm h).mpr (le_refl _)
  obtain ⟨g,hg,lo,hi⟩ := generic_band_from_seed (by decide) (by omega) sp p
  rwa [le_antisymm hi lo] at hg

end TensorGenericFamilies
#print axioms TensorGenericFamilies.eight_rank_after_border
#print axioms TensorGenericFamilies.eight_exact_after_border
#print axioms TensorGenericFamilies.nine_range_of_six
#print axioms TensorGenericFamilies.nine_exact_of_six
