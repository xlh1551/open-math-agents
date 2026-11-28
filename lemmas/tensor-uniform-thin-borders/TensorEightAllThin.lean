import EightVerified33
import TensorEightFromThins
namespace TensorUniformThinBorders
open TensorFixedSlice Arxiv.«0805.3777»
theorem eight_all {m : ℕ} (hm : 8≤m) {ds : List ℕ} (p : [8,m,m+1].Perm ds) :
    IsGenericRank ds (expected 8 m) := eight_all_of_last TensorModularMinor.EightFast33.spans hm p
end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.eight_all
