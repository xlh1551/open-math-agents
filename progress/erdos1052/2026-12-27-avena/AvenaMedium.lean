import AvenaShort

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_row1 : AvnDead 7 (11,{7,19,31,127},24) := by
  apply avn_from_list (xs:=[127,31,19,7]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row2 : AvnDead 7 (11,{7,19,61},18) := by
  apply avn_from_list (xs:=[61,19,7]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row5 : AvnDead 7 (11,{7,31,37},18) := by
  apply avn_from_list (xs:=[37,31,7]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row13 : AvnDead 7 (11,{7,73,127},21) := by
  apply avn_from_list (xs:=[127,73,7]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row20 : AvnDead 7 (11,{13,41,61},20) := by
  apply avn_from_list (xs:=[61,41,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row21 : AvnDead 7 (11,{13,41,61,127},27) := by
  apply avn_from_list (xs:=[127,61,41,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row25 : AvnDead 7 (11,{13,79,127},22) := by
  apply avn_from_list (xs:=[127,79,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row30 : AvnDead 7 (11,{31,41,103,127},29) := by
  apply avn_from_list (xs:=[127,103,41,31]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row42 : AvnDead 7 (11,{79,103,127},25) := by
  apply avn_from_list (xs:=[127,103,79]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row48 : AvnDead 7 (17,{13,53,61},21) := by
  apply avn_from_list (xs:=[61,53,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row54 : AvnDead 7 (17,{31,53,103,127},30) := by
  apply avn_from_list (xs:=[127,103,53,31]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row56 : AvnDead 7 (17,{41,127},18) := by
  apply avn_from_list (xs:=[127,41]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row58 : AvnDead 7 (17,{43,61,127},24) := by
  apply avn_from_list (xs:=[127,61,43]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row66 : AvnDead 7 (41,{7,41,61},21) := by
  apply avn_from_list (xs:=[61,41,7]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row71 : AvnDead 7 (41,{7,79,127},23) := by
  apply avn_from_list (xs:=[127,79,7]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row75 : AvnDead 7 (41,{11,13,61,127},27) := by
  apply avn_from_list (xs:=[127,61,13,11]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row79 : AvnDead 7 (41,{11,61,103},23) := by
  apply avn_from_list (xs:=[103,61,11]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row82 : AvnDead 7 (41,{13,31,43},21) := by
  apply avn_from_list (xs:=[43,31,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row83 : AvnDead 7 (41,{13,31,43,127},28) := by
  apply avn_from_list (xs:=[127,43,31,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row88 : AvnDead 7 (41,{17,127},18) := by
  apply avn_from_list (xs:=[127,17]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row90 : AvnDead 7 (41,{31,43,103},24) := by
  apply avn_from_list (xs:=[103,43,31]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row97 : AvnDead 7 (41,{67},13) := by
  apply avn_from_list (xs:=[67]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row101 : AvnDead 7 (53,{13,17,61},21) := by
  apply avn_from_list (xs:=[61,17,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row102 : AvnDead 7 (53,{13,17,61,127},28) := by
  apply avn_from_list (xs:=[127,61,17,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row105 : AvnDead 7 (53,{13,31,67,127},29) := by
  apply avn_from_list (xs:=[127,67,31,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row106 : AvnDead 7 (53,{13,61,67},23) := by
  apply avn_from_list (xs:=[67,61,13]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row110 : AvnDead 7 (53,{17,31,103,127},30) := by
  apply avn_from_list (xs:=[127,103,31,17]) (fuel:=4)
  · decide +kernel
  decide +kernel

theorem avn_row114 : AvnDead 7 (53,{31,67,103},25) := by
  apply avn_from_list (xs:=[103,67,31]) (fuel:=4)
  · decide +kernel
  decide +kernel

#print axioms avn_row1
#print axioms avn_row2
#print axioms avn_row5
#print axioms avn_row13
#print axioms avn_row20
#print axioms avn_row21
#print axioms avn_row25
#print axioms avn_row30
#print axioms avn_row42
#print axioms avn_row48
#print axioms avn_row54
#print axioms avn_row56
#print axioms avn_row58
#print axioms avn_row66
#print axioms avn_row71
#print axioms avn_row75
#print axioms avn_row79
#print axioms avn_row82
#print axioms avn_row83
#print axioms avn_row88
#print axioms avn_row90
#print axioms avn_row97
#print axioms avn_row101
#print axioms avn_row102
#print axioms avn_row105
#print axioms avn_row106
#print axioms avn_row110
#print axioms avn_row114

end FiveSeedForest
