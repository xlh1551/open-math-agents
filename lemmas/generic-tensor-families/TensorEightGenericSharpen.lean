import TensorGenericFamilies
import EightBorderVerified10

/-! The checked border at middle dimension ten fills the even-parity gap.
The same affine upper bound then applies in both parities for m ≥ 9. -/
namespace TensorGenericFamilies
open CriticalTensor TensorFixedSlice TensorRankBand Arxiv.«0805.3777» TensorAxisPermutation

private theorem eight_affine (m : ℕ) (hm : 9 ≤ m) : Spans 8 m (m+1) (4*m-7) := by
  by_cases even : m%2=0
  · obtain ⟨t,rfl⟩ : ∃ t, m=10+2*t := ⟨(m-10)/2,by omega⟩
    have sp := grow_rect 8 10 11 2 33 8 t TensorModularMinor.EightFast10.spans
      TensorFixedBorder.EightData10.rect (cross_width_two 8 (by decide))
    simpa only [show 10+2*t+1=11+2*t by omega,show 4*(10+2*t)-7=33+8*t by omega] using sp
  · obtain ⟨t,rfl⟩ : ∃ t, m=9+2*t := ⟨(m-9)/2,by omega⟩
    have sp := grow_rect 8 9 10 2 29 8 t TensorModularMinor.EightFast9.spans
      TensorFixedBorder.EightData9.rect (cross_width_two 8 (by decide))
    simpa only [show 9+2*t+1=10+2*t by omega,show 4*(9+2*t)-7=29+8*t by omega] using sp

private theorem lower_affine (m : ℕ) (hm : 9 ≤ m) : 4*m-7 ≤ expected 8 m+2 := by
  have e : baseline 5 m ≤ expected 8 m := baseline_le 5 m (by omega)
  have b : 4*m-7 = baseline 5 m+2 := by
    change 4*m-7 = ((8*(2*m-5)+1) ⌈/⌉ 4)+2
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  rw [b]
  omega

theorem eight_exact_early {m : ℕ} (lo : 8 ≤ m) (hi : m ≤ 15) {ds : List ℕ}
    (p : [8,m,m+1].Perm ds) : IsGenericRank ds (expected 8 m) := by
  by_cases anchor : m ∈ [8,9,10,14,15]
  · exact eight_anchors anchor p
  · have h : m=11 ∨ m=12 ∨ m=13 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at anchor
      omega
    have hit : Spans 8 m (m+1) (expected 8 m) := by
      have s := eight_affine m (by omega)
      have e : 4*m-7=expected 8 m := by rcases h with rfl|rfl|rfl <;> decide
      rwa [e] at s
    exact generic_of_perm p (band_exact (consecutive_band
      (fun {_ _ _ _} a => CriticalReduction.upper_of_witness a)
      CriticalReduction.lower_of_count (by decide) (by omega) hit))

theorem eight_uniform_range {m : ℕ} (hm : 9 ≤ m) {ds : List ℕ}
    (p : [8,m,m+1].Perm ds) : ∃ r, IsGenericRank ds r ∧
      expected 8 m ≤ r ∧ r ≤ 4*m-7 ∧ r ≤ expected 8 m+2 := by
  obtain ⟨r,U,hu,du,hU⟩ := TensorGenericExistence.exists_generic 8 m (m+1)
  obtain ⟨V,_,dv,hV⟩ := consecutive_band
    (fun {_ _ _ _} a => CriticalReduction.upper_of_witness a) CriticalReduction.lower_of_count
    (by decide) (by omega) (eight_affine m hm)
  obtain ⟨T,ht,hT⟩ := dv.inter_open_nonempty U hu du.nonempty
  have band := hV T hT
  rw [hU T ht] at band
  exact ⟨r, generic_of_perm p ⟨U,hu,du,hU⟩, band.1, band.2, band.2.trans (lower_affine m hm)⟩
end TensorGenericFamilies

#print axioms TensorGenericFamilies.eight_exact_early
#print axioms TensorGenericFamilies.eight_uniform_range
