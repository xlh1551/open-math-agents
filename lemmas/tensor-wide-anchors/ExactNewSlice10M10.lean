import TensorSeedConsequences
import NewSlice10AVerified10
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem rank_10_10 {ds : List ℕ} (p : [10,10,11].Perm ds) : IsGenericRank ds 38 :=
  exact_generic_of_anchor (a:=10) (b:=10) (by decide) (by decide) TensorModularMinor.NewSlice10AFast10.spans p
theorem chart_10_10 : TensorThinTarget.registeredChart 10 10 :=
  chart_of_seed (by decide) (by decide) TensorModularMinor.NewSlice10AFast10.spans
theorem upper_10_10 (t : ℕ) {ds : List ℕ} (p : [10,10+2*t,10+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 10 (10+2*t) ≤ g ∧ g ≤ 38+10*t ∧
      g ≤ expected 10 (10+2*t)+5 :=
  parity_from_seed (n:=10) (b:=10) (by decide) (by decide) TensorModularMinor.NewSlice10AFast10.spans t p
end TensorSeedConsequences
#print axioms TensorSeedConsequences.rank_10_10
#print axioms TensorSeedConsequences.chart_10_10
#print axioms TensorSeedConsequences.upper_10_10
