import TensorNineFromThins
import NineVerified18
namespace TensorUniformThinBorders
open TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem nine_exact_18 {ds : List ℕ} (p : [9,18,19].Perm ds) :
    IsGenericRank ds 70 :=
  exact_generic_of_anchor (a:=9) (b:=18) (by decide) (by decide) TensorModularMinor.NineFast18.spans p
theorem nine_tail_18 (t : ℕ) {ds : List ℕ} (p : [9,18+2*t,18+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 (18+2*t) ≤ g ∧ g ≤ 70+9*t ∧ g ≤ expected 9 (18+2*t)+2 :=
  generic_from_anchor (a:=6) (b:=18) (by decide) TensorModularMinor.NineFast18.spans
    (at_expected (by decide) nine_border_pair (by decide) (by decide)) t p
end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.nine_exact_18
#print axioms TensorUniformThinBorders.nine_tail_18
