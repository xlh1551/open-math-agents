import AvenaNorth

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_row65 : AvnDead 7 (41,{7,31,79},21) := by
  apply avn_from_list (xs:=[79,31,7]) (fuel:=30)
  · decide +kernel
  decide +kernel

#print axioms avn_row65

end FiveSeedForest
