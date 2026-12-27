import AvenaWest

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_row112 : AvnDead 7 (53,{17,61,103,127},31) := by
  apply avn_from_list (xs:=[127,103,61,17]) (fuel:=18)
  · decide +kernel
  decide +kernel

#print axioms avn_row112

end FiveSeedForest
