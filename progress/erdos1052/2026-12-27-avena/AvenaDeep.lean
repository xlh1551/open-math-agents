import AvenaLong

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_row84 : AvnDead 7 (41,{13,41},16) := by
  apply avn_from_list (xs:=[41,13]) (fuel:=12)
  · decide +kernel
  decide +kernel

theorem avn_row3 : AvnDead 7 (11,{7,19,61,127},25) := by
  apply avn_from_list (xs:=[127,61,19,7]) (fuel:=12)
  · decide +kernel
  decide +kernel

theorem avn_row19 : AvnDead 7 (11,{13,31,79},20) := by
  apply avn_from_list (xs:=[79,31,13]) (fuel:=14)
  · decide +kernel
  decide +kernel

#print axioms avn_row84
#print axioms avn_row3
#print axioms avn_row19

end FiveSeedForest
