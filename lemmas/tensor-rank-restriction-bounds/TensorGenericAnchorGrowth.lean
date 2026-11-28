import TensorGenericFamilies
import TensorFixedSliceExcess

/-! A single checked seed and width-two border control actual generic ranks
of all formats on the same parity tail, in any ordering of the axes.
The geometric rank criteria are by @mattdorman. Assembly by @xlh1551. -/
namespace TensorGenericFamilies
open CriticalTensor TensorFixedSlice TensorRankBand Arxiv.«0805.3777» TensorAxisPermutation

theorem generic_from_anchor {a b : ℕ} (hb : a+3 ≤ b)
    (seed : Spans (a+3) b (b+1) (expected (a+3) b))
    (border : RectBorder (a+3) b (b+1) 2 (expected (a+3) b) (a+3))
    (t : ℕ) {ds : List ℕ} (p : [a+3,b+2*t,b+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected (a+3) (b+2*t) ≤ g ∧
      g ≤ expected (a+3) b + (a+3)*t ∧
      g ≤ expected (a+3) (b+2*t) + (expected (a+3) b - baseline a b) := by
  have sp := grow_rect (a+3) b (b+1) 2 (expected (a+3) b) (a+3) t seed border
    (cross_width_two (a+3) (by omega))
  rw [show b+1+2*t=b+2*t+1 by omega] at sp
  obtain ⟨g,U,hu,du,hU⟩ := TensorGenericExistence.exists_generic (a+3) (b+2*t) (b+2*t+1)
  obtain ⟨V,_,dv,hV⟩ := consecutive_band
    (fun {_ _ _ _} x => CriticalReduction.upper_of_witness x) CriticalReduction.lower_of_count
    (by omega) (by omega) sp
  obtain ⟨T,ht,hT⟩ := dv.inter_open_nonempty U hu du.nonempty
  obtain ⟨lo,hi⟩ := hV T hT
  rw [hU T ht] at lo hi
  have early := baseline_le a b (by omega)
  have late := baseline_le a (b+2*t) (by omega)
  rw [baseline_growth a b t (by omega)] at late
  exact ⟨g,generic_of_perm p ⟨U,hu,du,hU⟩,lo,hi,by omega⟩
end TensorGenericFamilies
#print axioms TensorGenericFamilies.generic_from_anchor
