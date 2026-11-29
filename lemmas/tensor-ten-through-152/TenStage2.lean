import TenStageArithmetic
import NewSlice10AVerified10
import NewSlice10AVerified11
import TenAnchor13
import TenAnchor14
import TenAnchor18
import TenAnchor19
import TenCompact27
import TenUnequalRank28
import TenCompact48
import TenUnequalRank49
namespace TenStage2
open TenStageArithmetic FriedlandRegularGrowth FriedlandRegularGrowth.CriticalTensor FriedlandRegularGrowth.TensorFixedSlice Arxiv.«0805.3777»
theorem anchors_ready (j : ℕ) (mem : j∈anchors) (cap : j≤limit 2+1) : Spans 10 j (j+1) (expected 10 j) := by
  change j≤49 at cap
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TensorModularMinor.NewSlice10AFast10.spans
  · exact TensorModularMinor.NewSlice10AFast11.spans
  · exact TensorModularMinor.TenAnchor13.spans
  · exact TensorModularMinor.TenAnchor14.spans
  · exact TensorModularMinor.TenAnchor18.spans
  · exact TensorModularMinor.TenAnchor19.spans
  · exact TenCompact27.spans
  · exact TenUnequalRank28.spans
  · exact TenCompact48.spans
  · exact TenUnequalRank49.spans
  · omega
  · omega
theorem frontier (m : ℕ) (hm : 10≤m) {ds : List ℕ} (fmt : [10,m,m+1].Perm ds) : ∃g, IsGenericRank ds g ∧ expected 10 m≤g ∧ g≤expected 10 m+1 ∧ (m<153 → g=expected 10 m) :=
  family 2 anchors_ready m hm fmt
end TenStage2
#print axioms TenStage2.frontier
