import TensorNineFromThins
import TensorGenericParityExtension
import NineVerified11
import NineVerified12
import NineVerified15
import NineVerified18
namespace TensorUniformThinBorders
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem nine_six_seeds : nineSmallCertificates := by
  apply nine_from_six_seed_only
  intro b h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact TensorModularMinor.NineFast9.spans
  · exact TensorModularMinor.NineFast10.spans
  · exact TensorModularMinor.NineFast11.spans
  · exact TensorModularMinor.NineFast12.spans
  · exact TensorModularMinor.NineFast15.spans
  · exact TensorModularMinor.NineFast18.spans
theorem nine_within_two (m : ℕ) (hm : 9≤m) {ds : List ℕ} (p : [9,m,m+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 m ≤ g ∧ g ≤ expected 9 m+2 :=
  nine_range_of_six nine_six_seeds m hm p
theorem nine_exact_range (m : ℕ) (hm : 9≤m) (h : m<23 ∨ m%2=0 ∧ m<32)
    {ds : List ℕ} (p : [9,m,m+1].Perm ds) : IsGenericRank ds (expected 9 m) :=
  nine_exact_of_six nine_six_seeds m hm h p
end TensorUniformThinBorders
#print axioms TensorUniformThinBorders.nine_six_seeds
#print axioms TensorUniformThinBorders.nine_within_two
#print axioms TensorUniformThinBorders.nine_exact_range
