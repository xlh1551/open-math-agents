import TensorSeedConsequences
import NewSlice11AVerified11
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem rank_11_11 {ds : List ℕ} (p : [11,11,12].Perm ds) : IsGenericRank ds 46 :=
  exact_generic_of_anchor (a:=11) (b:=11) (by decide) (by decide) TensorModularMinor.NewSlice11AFast11.spans p
theorem chart_11_11 : TensorThinTarget.registeredChart 11 11 :=
  chart_of_seed (by decide) (by decide) TensorModularMinor.NewSlice11AFast11.spans
theorem upper_11_11 (t : ℕ) {ds : List ℕ} (p : [11,11+2*t,11+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 11 (11+2*t) ≤ g ∧ g ≤ 46+11*t ∧
      g ≤ expected 11 (11+2*t)+7 :=
  parity_from_seed (n:=11) (b:=11) (by decide) (by decide) TensorModularMinor.NewSlice11AFast11.spans t p
end TensorSeedConsequences
#print axioms TensorSeedConsequences.rank_11_11
#print axioms TensorSeedConsequences.chart_11_11
#print axioms TensorSeedConsequences.upper_11_11
