import Amaryllis53Power

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 480000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

def aml27 : List ℕ := [623617,10383361,68662273]

theorem aml_test : amlPart (2^27) (amlList aml27) (fun _ => true) 12 = true := by
  decide +kernel

theorem aml_checks : amlChecks (2^27) (amlList aml27) :=
  fun _ => ⟨fun _ => true,12,rfl,aml_test⟩

#print axioms aml_test
#print axioms aml_checks

end FiveSeedForest
