import TensorNineFromThins
import NineVerified12
namespace TensorUniformThinBorders
open TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem nine_exact_12 {ds : List ℕ} (p : [9,12,13].Perm ds) :
    IsGenericRank ds 44 :=
  exact_generic_of_anchor (a:=9) (b:=12) (by decide) (by decide) TensorModularMinor.NineFast12.spans p
theorem nine_tail_12 (t : ℕ) {ds : List ℕ} (p : [9,12+2*t,12+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 (12+2*t) ≤ g ∧ g ≤ 44+9*t ∧ g ≤ expected 9 (12+2*t)+3 :=
  generic_from_anchor (a:=6) (b:=12) (by decide) TensorModularMinor.NineFast12.spans
    (at_expected (by decide) nine_border_pair (by decide) (by decide)) t p
end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.nine_exact_12
#print axioms TensorUniformThinBorders.nine_tail_12
