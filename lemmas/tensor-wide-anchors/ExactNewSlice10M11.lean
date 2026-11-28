import TensorSeedConsequences
import NewSlice10AVerified11
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem rank_10_11 {ds : List ℕ} (p : [10,11,12].Perm ds) : IsGenericRank ds 43 :=
  exact_generic_of_anchor (a:=10) (b:=11) (by decide) (by decide) TensorModularMinor.NewSlice10AFast11.spans p
theorem chart_10_11 : TensorThinTarget.registeredChart 10 11 :=
  chart_of_seed (by decide) (by decide) TensorModularMinor.NewSlice10AFast11.spans
theorem upper_10_11 (t : ℕ) {ds : List ℕ} (p : [10,11+2*t,11+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 10 (11+2*t) ≤ g ∧ g ≤ 43+10*t ∧
      g ≤ expected 10 (11+2*t)+5 :=
  parity_from_seed (n:=10) (b:=11) (by decide) (by decide) TensorModularMinor.NewSlice10AFast11.spans t p
end TensorSeedConsequences
#print axioms TensorSeedConsequences.rank_10_11
#print axioms TensorSeedConsequences.chart_10_11
#print axioms TensorSeedConsequences.upper_10_11
