import TensorNineFromThins
import NineVerified15
namespace TensorUniformThinBorders
open TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem nine_exact_15 {ds : List ℕ} (p : [9,15,16].Perm ds) :
    IsGenericRank ds 57 :=
  exact_generic_of_anchor (a:=9) (b:=15) (by decide) (by decide) TensorModularMinor.NineFast15.spans p
theorem nine_tail_15 (t : ℕ) {ds : List ℕ} (p : [9,15+2*t,15+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 (15+2*t) ≤ g ∧ g ≤ 57+9*t ∧ g ≤ expected 9 (15+2*t)+2 :=
  generic_from_anchor (a:=6) (b:=15) (by decide) TensorModularMinor.NineFast15.spans
    (at_expected (by decide) nine_border_pair (by decide) (by decide)) t p
end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.nine_exact_15
#print axioms TensorUniformThinBorders.nine_tail_15
