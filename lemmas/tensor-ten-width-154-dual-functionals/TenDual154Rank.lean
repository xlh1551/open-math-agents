import TenDual154Ambient
import TenDual154All
namespace TenDual154
open LinearMap
theorem actual_private_annihilated : oldSpace≤LinearMap.ker tests := all_private_zero all_geometric_rows
theorem actual_shared_onto : Function.Surjective (tests.comp shared) := by
  intro b
  obtain ⟨u,hu⟩ := shared_onto_of_words (fun r => (all_geometric_rows r).2.2.2) b
  exact ⟨u,(shared_composition u).trans hu⟩
theorem width154_rank_gain :
    Module.finrank F oldSpace+161≤Module.finrank F ↥(oldSpace ⊔ LinearMap.range shared : Submodule F Ambient) :=
  rank_gain_from all_geometric_rows
end TenDual154
#print axioms TenDual154.actual_private_annihilated
#print axioms TenDual154.actual_shared_onto
#print axioms TenDual154.width154_rank_gain
