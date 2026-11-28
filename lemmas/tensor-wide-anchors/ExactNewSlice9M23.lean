import TensorSeedConsequences
import NewSlice9AVerified23
namespace TensorSeedConsequences
open CriticalTensor TensorFixedSlice TensorGenericFamilies Arxiv.«0805.3777»
theorem rank_9_23 {ds : List ℕ} (p : [9,23,24].Perm ds) : IsGenericRank ds 92 :=
  exact_generic_of_anchor (a:=9) (b:=23) (by decide) (by decide) TensorModularMinor.NewSlice9AFast23.spans p
theorem chart_9_23 : TensorThinTarget.registeredChart 9 23 :=
  chart_of_seed (by decide) (by decide) TensorModularMinor.NewSlice9AFast23.spans
theorem upper_9_23 (t : ℕ) {ds : List ℕ} (p : [9,23+2*t,23+2*t+1].Perm ds) :
    ∃ g, IsGenericRank ds g ∧ expected 9 (23+2*t) ≤ g ∧ g ≤ 92+9*t ∧
      g ≤ expected 9 (23+2*t)+1 :=
  parity_from_seed (n:=9) (b:=23) (by decide) (by decide) TensorModularMinor.NewSlice9AFast23.spans t p
end TensorSeedConsequences
#print axioms TensorSeedConsequences.rank_9_23
#print axioms TensorSeedConsequences.chart_9_23
#print axioms TensorSeedConsequences.upper_9_23
