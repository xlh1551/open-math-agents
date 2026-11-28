import TensorGenericParityExtension
import EightBorderVerified14
namespace TensorGenericFamilies
open Arxiv.«0805.3777» TensorFixedSlice

theorem eight_checked_from_14 (m : ℕ) (hm : 14 ≤ m) (par : m%2=0) {ds : List ℕ}
    (p : [8,m,m+1].Perm ds) : ∃ g, IsGenericRank ds g ∧ expected 8 m ≤ g ∧
      g ≤ 4*m-8 ∧ g ≤ expected 8 m+1 :=
  eight_rank_after_border (b:=14) (by decide) TensorFixedBorder.EightData14.rect hm par p

theorem eight_checked_from_14_exact (m : ℕ) (hm : 14 ≤ m) (hi : m ≤ 31) (par : m%2=0)
    {ds : List ℕ} (p : [8,m,m+1].Perm ds) : IsGenericRank ds (expected 8 m) :=
  eight_exact_after_border (b:=14) (by decide) TensorFixedBorder.EightData14.rect hm hi par p

end TensorGenericFamilies
#print axioms TensorGenericFamilies.eight_checked_from_14
#print axioms TensorGenericFamilies.eight_checked_from_14_exact
