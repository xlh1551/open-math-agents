import TensorGenericFamilies
import EightVerified32
import NineVerified10
namespace TensorGenericFamilies
open CriticalTensor TensorRankBand TensorFixedSlice Arxiv.«0805.3777» TensorAxisPermutation

theorem exact_generic_of_anchor {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (seed : Spans a b (b+1) (expected a b)) {ds : List ℕ} (p : [a,b,b+1].Perm ds) :
    IsGenericRank ds (expected a b) :=
  generic_of_perm p (band_exact (consecutive_band
    (fun {_ _ _ _} sp => CriticalReduction.upper_of_witness sp)
    CriticalReduction.lower_of_count ha hb seed))

theorem eight_middle_32 {ds : List ℕ} (p : [8,32,33].Perm ds) : IsGenericRank ds 119 :=
  exact_generic_of_anchor (a:=8) (b:=32) (by decide) (by decide) TensorModularMinor.EightFast32.spans p

theorem nine_middle_10 {ds : List ℕ} (p : [9,10,11].Perm ds) : IsGenericRank ds 36 :=
  exact_generic_of_anchor (a:=9) (b:=10) (by decide) (by decide) TensorModularMinor.NineFast10.spans p

end TensorGenericFamilies
#print axioms TensorGenericFamilies.exact_generic_of_anchor
#print axioms TensorGenericFamilies.eight_middle_32
#print axioms TensorGenericFamilies.nine_middle_10
