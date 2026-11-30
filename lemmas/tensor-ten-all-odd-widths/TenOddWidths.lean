import TenCompact153
import TenFinalParity
namespace TenOddWidths
open TenStageArithmetic FriedlandRegularGrowth FriedlandRegularGrowth.CriticalTensor FriedlandRegularGrowth.TensorFixedSlice Arxiv.«0805.3777»

/-- Every odd middle width has the expected generic rank, in any order of the factors. -/
theorem generic (m : ℕ) (hm : 10≤m) (odd : m%2=1) {ds : List ℕ} (fmt : [10,m,m+1].Perm ds) :
    IsGenericRank ds (expected 10 m) :=
  TenFinalParity.same_parity (b:=153) (Or.inl rfl) (by convert TenCompact153.spans using 1 <;> decide)
    m hm (by omega) fmt
end TenOddWidths
#print axioms TenOddWidths.generic
