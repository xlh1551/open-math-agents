import TensorSeedConsequences
import NewSlice12AVerified13
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem rank_12_13 {ds : List ℕ} (p : [12,13,14].Perm ds) : IsGenericRank ds 60 :=
  exact_generic_of_anchor (a:=12) (b:=13) (by decide) (by decide) TensorModularMinor.NewSlice12AFast13.spans p
theorem chart_12_13 : TensorThinTarget.registeredChart 12 13 :=
  chart_of_seed (by decide) (by decide) TensorModularMinor.NewSlice12AFast13.spans
theorem upper_12_13 (t : ℕ) {ds : List ℕ} (p : [12,13+2*t,13+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 12 (13+2*t) ≤ g ∧ g ≤ 60+12*t ∧
      g ≤ expected 12 (13+2*t)+8 :=
  parity_from_seed (n:=12) (b:=13) (by decide) (by decide) TensorModularMinor.NewSlice12AFast13.spans t p
end TensorSeedConsequences
#print axioms TensorSeedConsequences.rank_12_13
#print axioms TensorSeedConsequences.chart_12_13
#print axioms TensorSeedConsequences.upper_12_13
