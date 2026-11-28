import TensorSeedConsequences
import NewSlice11AVerified12
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem rank_11_12 {ds : List ℕ} (p : [11,12,13].Perm ds) : IsGenericRank ds 51 :=
  exact_generic_of_anchor (a:=11) (b:=12) (by decide) (by decide) TensorModularMinor.NewSlice11AFast12.spans p
theorem chart_11_12 : TensorThinTarget.registeredChart 11 12 :=
  chart_of_seed (by decide) (by decide) TensorModularMinor.NewSlice11AFast12.spans
theorem upper_11_12 (t : ℕ) {ds : List ℕ} (p : [11,12+2*t,12+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 11 (12+2*t) ≤ g ∧ g ≤ 51+11*t ∧
      g ≤ expected 11 (12+2*t)+6 :=
  parity_from_seed (n:=11) (b:=12) (by decide) (by decide) TensorModularMinor.NewSlice11AFast12.spans t p
end TensorSeedConsequences
#print axioms TensorSeedConsequences.rank_11_12
#print axioms TensorSeedConsequences.chart_11_12
#print axioms TensorSeedConsequences.upper_11_12
