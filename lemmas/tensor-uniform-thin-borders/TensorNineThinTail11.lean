import TensorNineFromThins
import NineVerified11
namespace TensorUniformThinBorders
open TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem nine_exact_11 {ds : List ℕ} (p : [9,11,12].Perm ds) :
    IsGenericRank ds 40 :=
  exact_generic_of_anchor (a:=9) (b:=11) (by decide) (by decide) TensorModularMinor.NineFast11.spans p
theorem nine_tail_11 (t : ℕ) {ds : List ℕ} (p : [9,11+2*t,11+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 (11+2*t) ≤ g ∧ g ≤ 40+9*t ∧ g ≤ expected 9 (11+2*t)+3 :=
  generic_from_anchor (a:=6) (b:=11) (by decide) TensorModularMinor.NineFast11.spans
    (at_expected (by decide) nine_border_pair (by decide) (by decide)) t p
end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.nine_exact_11
#print axioms TensorUniformThinBorders.nine_tail_11
