import TensorRankBand
import SevenGenericRank
import TensorAxisPermutation
import TensorGenericExistence

/-! # Generic complex tensor ranks in the six-, seven- and eight-slice families
The two geometric bounds are by @mattdorman (#3300). The finite data,
propagation certificates, axis transport and assembly are by @xlh1551.
-/
namespace TensorGenericFamilies
open TensorRankBand TensorFixedSlice TensorAxisPermutation Arxiv.«0805.3777» Set

private theorem upper : UpperBound :=
  fun {_ _ _ _} witness => CriticalReduction.upper_of_witness witness

private theorem lower : DimensionBound := CriticalReduction.lower_of_count

theorem six {m : ℕ} (hm : 6 ≤ m) {ds : List ℕ} (p : [6,m,m+1].Perm ds) :
    IsGenericRank ds (expected 6 m) := generic_of_perm p (six_generic upper lower m hm)

theorem seven {m : ℕ} (hm : 7 ≤ m) {ds : List ℕ} (p : [7,m,m+1].Perm ds) :
    IsGenericRank ds (expected 7 m) := by
  apply generic_of_perm p
  simpa only [expected, show 2*m+7-1=2*m+6 by omega] using TensorSevenGrowth.generic_rank_every_size m hm

theorem eight_anchors {m : ℕ} (hm : m ∈ [8,9,10,14,15]) {ds : List ℕ}
    (p : [8,m,m+1].Perm ds) : IsGenericRank ds (expected 8 m) :=
  generic_of_perm p (eight_generic_anchors upper lower m hm)

theorem eight_range {m : ℕ} (hm : 8 ≤ m) {ds : List ℕ} (p : [8,m,m+1].Perm ds) :
    ∃ r, IsGenericRank ds r ∧ expected 8 m ≤ r ∧
      r ≤ expected 8 m + if m%2=0 then 3 else 2 := by
  obtain ⟨r,g⟩ := TensorGenericExistence.exists_generic 8 m (m+1)
  obtain ⟨U,hu,du,hr⟩ := g
  obtain ⟨V,_,dv,hV⟩ := eight_generic_band upper lower m hm
  obtain ⟨T,htU,htV⟩ := dv.inter_open_nonempty U hu du.nonempty
  refine ⟨r, generic_of_perm p ⟨U,hu,du,hr⟩, ?_⟩
  simpa only [hr T htU] using hV T htV

end TensorGenericFamilies
#print axioms TensorGenericFamilies.six
#print axioms TensorGenericFamilies.seven
#print axioms TensorGenericFamilies.eight_anchors
#print axioms TensorGenericFamilies.eight_range
