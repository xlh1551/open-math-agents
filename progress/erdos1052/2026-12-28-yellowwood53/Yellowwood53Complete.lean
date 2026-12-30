import Yellowwood53Second

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n q : ℕ} {S : Finset ℕ}

theorem yyw_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (four : 4 ∣ n.factorization 11)
    (qm : q ∈ crdOutside n S \ S) (hit : yrrRoot n S q) :
    3072 ∣ q-1 ∧ q ≠ 623617 ∧ q ≠ 10383361 := by
  have sm : 17 ∈ S := by rw [shape]; decide
  obtain ⟨step, either⟩ := yrr_root D large shape four qm hit
  refine ⟨step, ?_, ?_⟩
  · rintro rfl
    exact yyw_first D large sm (either.resolve_left (by decide))
  rintro rfl
  exact yyw_second D large sm (either.resolve_left (by decide))

#print axioms yyw_complete

end FiveSeedForest
