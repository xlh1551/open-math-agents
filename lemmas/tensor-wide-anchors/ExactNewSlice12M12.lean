import TensorSeedConsequences
import NewSlice12AVerified12
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem rank_12_12 {ds : List ℕ} (p : [12,12,13].Perm ds) : IsGenericRank ds 54 :=
  exact_generic_of_anchor (a:=12) (b:=12) (by decide) (by decide) TensorModularMinor.NewSlice12AFast12.spans p
theorem chart_12_12 : TensorThinTarget.registeredChart 12 12 :=
  chart_of_seed (by decide) (by decide) TensorModularMinor.NewSlice12AFast12.spans
theorem upper_12_12 (t : ℕ) {ds : List ℕ} (p : [12,12+2*t,12+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 12 (12+2*t) ≤ g ∧ g ≤ 54+12*t ∧
      g ≤ expected 12 (12+2*t)+8 :=
  parity_from_seed (n:=12) (b:=12) (by decide) (by decide) TensorModularMinor.NewSlice12AFast12.spans t p
end TensorSeedConsequences
#print axioms TensorSeedConsequences.rank_12_12
#print axioms TensorSeedConsequences.chart_12_12
#print axioms TensorSeedConsequences.upper_12_12
