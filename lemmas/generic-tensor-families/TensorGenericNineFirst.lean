import TensorGenericFamilies
import NineVerified9
namespace TensorGenericFamilies
open CriticalTensor TensorFixedSlice TensorRankBand Arxiv.«0805.3777» TensorAxisPermutation

/-- The first nine-slice seed gives generic complex rank 32 in any axis order. -/
theorem nine_first {ds : List ℕ} (p : [9,9,10].Perm ds) : IsGenericRank ds 32 := by
  apply generic_of_perm p
  apply band_exact
  exact consecutive_band (fun {_ _ _ _} a => CriticalReduction.upper_of_witness a)
    CriticalReduction.lower_of_count (by decide : 2 ≤ 9) (by decide : 1 ≤ 9)
    TensorModularMinor.NineFast9.spans
end TensorGenericFamilies
#print axioms TensorGenericFamilies.nine_first
