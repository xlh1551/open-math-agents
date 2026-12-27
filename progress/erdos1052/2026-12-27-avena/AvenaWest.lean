import AvenaDeep

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_row6 : AvnDead 7 (11,{7,31,37,127},25) := by
  apply avn_from_list (xs:=[127,37,31,7]) (fuel:=26)
  · decide +kernel
  decide +kernel

#print axioms avn_row6

end FiveSeedForest
