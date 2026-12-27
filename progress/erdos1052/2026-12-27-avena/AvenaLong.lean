import AvenaMedium

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_row34 : AvnDead 7 (11,{41,61,103},23) := by
  apply avn_from_list (xs:=[103,61,41]) (fuel:=6)
  · decide +kernel
  decide +kernel

theorem avn_row35 : AvnDead 7 (11,{41,61,103,127},30) := by
  apply avn_from_list (xs:=[127,103,61,41]) (fuel:=6)
  · decide +kernel
  decide +kernel

theorem avn_row49 : AvnDead 7 (17,{13,53,61,127},28) := by
  apply avn_from_list (xs:=[127,61,53,13]) (fuel:=6)
  · decide +kernel
  decide +kernel

theorem avn_row59 : AvnDead 7 (17,{53,61,103},24) := by
  apply avn_from_list (xs:=[103,61,53]) (fuel:=6)
  · decide +kernel
  decide +kernel

theorem avn_row60 : AvnDead 7 (17,{53,61,103,127},31) := by
  apply avn_from_list (xs:=[127,103,61,53]) (fuel:=8)
  · decide +kernel
  decide +kernel

theorem avn_row67 : AvnDead 7 (41,{7,41,61,127},28) := by
  apply avn_from_list (xs:=[127,61,41,7]) (fuel:=6)
  · decide +kernel
  decide +kernel

theorem avn_row80 : AvnDead 7 (41,{11,61,103,127},30) := by
  apply avn_from_list (xs:=[127,103,61,11]) (fuel:=6)
  · decide +kernel
  decide +kernel

theorem avn_row111 : AvnDead 7 (53,{17,61,103},24) := by
  apply avn_from_list (xs:=[103,61,17]) (fuel:=6)
  · decide +kernel
  decide +kernel

theorem avn_row115 : AvnDead 7 (53,{31,67,103,127},32) := by
  apply avn_from_list (xs:=[127,103,67,31]) (fuel:=6)
  · decide +kernel
  decide +kernel

#print axioms avn_row34
#print axioms avn_row35
#print axioms avn_row49
#print axioms avn_row59
#print axioms avn_row60
#print axioms avn_row67
#print axioms avn_row80
#print axioms avn_row111
#print axioms avn_row115

end FiveSeedForest
