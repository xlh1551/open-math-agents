import AvenaMatch

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 24000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem avn_row0 : AvnDead 7 (11,{7,19,31},17) := by
  apply avn_from_list (xs:=[31,19,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row4 : AvnDead 7 (11,{7,19,127},19) := by
  apply avn_from_list (xs:=[127,19,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row7 : AvnDead 7 (11,{7,31,79,127},26) := by
  apply avn_from_list (xs:=[127,79,31,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row8 : AvnDead 7 (11,{7,37},13) := by
  apply avn_from_list (xs:=[37,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row9 : AvnDead 7 (11,{7,37,127},20) := by
  apply avn_from_list (xs:=[127,37,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row10 : AvnDead 7 (11,{7,61,79},20) := by
  apply avn_from_list (xs:=[79,61,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row11 : AvnDead 7 (11,{7,61,79,127},27) := by
  apply avn_from_list (xs:=[127,79,61,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row12 : AvnDead 7 (11,{7,73},14) := by
  apply avn_from_list (xs:=[73,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row14 : AvnDead 7 (11,{11,13,61,127},25) := by
  apply avn_from_list (xs:=[127,61,13,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row15 : AvnDead 7 (11,{11,61,103,127},28) := by
  apply avn_from_list (xs:=[127,103,61,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row16 : AvnDead 7 (11,{13,31,41},19) := by
  apply avn_from_list (xs:=[41,31,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row17 : AvnDead 7 (11,{13,31,41,127},26) := by
  apply avn_from_list (xs:=[127,41,31,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row18 : AvnDead 7 (11,{13,31,43,127},26) := by
  apply avn_from_list (xs:=[127,43,31,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row22 : AvnDead 7 (11,{13,41,127},21) := by
  apply avn_from_list (xs:=[127,41,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row23 : AvnDead 7 (11,{13,43,61,127},27) := by
  apply avn_from_list (xs:=[127,61,43,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row24 : AvnDead 7 (11,{13,79},15) := by
  apply avn_from_list (xs:=[79,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row26 : AvnDead 7 (11,{17,31,127},21) := by
  apply avn_from_list (xs:=[127,31,17]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row27 : AvnDead 7 (11,{17,61},15) := by
  apply avn_from_list (xs:=[61,17]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row28 : AvnDead 7 (11,{17,61,127},22) := by
  apply avn_from_list (xs:=[127,61,17]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row29 : AvnDead 7 (11,{31,41,103},22) := by
  apply avn_from_list (xs:=[103,41,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row31 : AvnDead 7 (11,{31,43,103,127},29) := by
  apply avn_from_list (xs:=[127,103,43,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row32 : AvnDead 7 (11,{31,67},16) := by
  apply avn_from_list (xs:=[67,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row33 : AvnDead 7 (11,{31,67,127},23) := by
  apply avn_from_list (xs:=[127,67,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row36 : AvnDead 7 (11,{41,103,127},24) := by
  apply avn_from_list (xs:=[127,103,41]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row37 : AvnDead 7 (11,{43,61,103},23) := by
  apply avn_from_list (xs:=[103,61,43]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row38 : AvnDead 7 (11,{43,61,103,127},30) := by
  apply avn_from_list (xs:=[127,103,61,43]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row39 : AvnDead 7 (11,{61,67},17) := by
  apply avn_from_list (xs:=[67,61]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row40 : AvnDead 7 (11,{61,67,127},24) := by
  apply avn_from_list (xs:=[127,67,61]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row41 : AvnDead 7 (11,{79,103},18) := by
  apply avn_from_list (xs:=[103,79]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row43 : AvnDead 7 (17,{11,31,127},21) := by
  apply avn_from_list (xs:=[127,31,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row44 : AvnDead 7 (17,{11,61},15) := by
  apply avn_from_list (xs:=[61,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row45 : AvnDead 7 (17,{11,61,127},22) := by
  apply avn_from_list (xs:=[127,61,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row46 : AvnDead 7 (17,{13,31,53},20) := by
  apply avn_from_list (xs:=[53,31,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row47 : AvnDead 7 (17,{13,31,53,127},27) := by
  apply avn_from_list (xs:=[127,53,31,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row50 : AvnDead 7 (17,{13,53,127},22) := by
  apply avn_from_list (xs:=[127,53,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row51 : AvnDead 7 (17,{31,43},16) := by
  apply avn_from_list (xs:=[43,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row52 : AvnDead 7 (17,{31,43,127},23) := by
  apply avn_from_list (xs:=[127,43,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row53 : AvnDead 7 (17,{31,53,103},23) := by
  apply avn_from_list (xs:=[103,53,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row55 : AvnDead 7 (17,{41},11) := by
  apply avn_from_list (xs:=[41]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row57 : AvnDead 7 (17,{43,61},17) := by
  apply avn_from_list (xs:=[61,43]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row61 : AvnDead 7 (17,{53,103,127},25) := by
  apply avn_from_list (xs:=[127,103,53]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row62 : AvnDead 7 (41,{7,31,41},20) := by
  apply avn_from_list (xs:=[41,31,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row63 : AvnDead 7 (41,{7,31,41,127},27) := by
  apply avn_from_list (xs:=[127,41,31,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row64 : AvnDead 7 (41,{7,31,43,127},27) := by
  apply avn_from_list (xs:=[127,43,31,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row68 : AvnDead 7 (41,{7,41,127},22) := by
  apply avn_from_list (xs:=[127,41,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row69 : AvnDead 7 (41,{7,43,61,127},28) := by
  apply avn_from_list (xs:=[127,61,43,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row70 : AvnDead 7 (41,{7,79},16) := by
  apply avn_from_list (xs:=[79,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row72 : AvnDead 7 (41,{11,13,31},19) := by
  apply avn_from_list (xs:=[31,13,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row73 : AvnDead 7 (41,{11,13,31,127},26) := by
  apply avn_from_list (xs:=[127,31,13,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row74 : AvnDead 7 (41,{11,13,61},20) := by
  apply avn_from_list (xs:=[61,13,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row76 : AvnDead 7 (41,{11,13,127},21) := by
  apply avn_from_list (xs:=[127,13,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row77 : AvnDead 7 (41,{11,31,103},22) := by
  apply avn_from_list (xs:=[103,31,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row78 : AvnDead 7 (41,{11,31,103,127},29) := by
  apply avn_from_list (xs:=[127,103,31,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row81 : AvnDead 7 (41,{11,103,127},24) := by
  apply avn_from_list (xs:=[127,103,11]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row85 : AvnDead 7 (41,{13,43},16) := by
  apply avn_from_list (xs:=[43,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row86 : AvnDead 7 (41,{13,43,127},23) := by
  apply avn_from_list (xs:=[127,43,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row87 : AvnDead 7 (41,{17},11) := by
  apply avn_from_list (xs:=[17]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row89 : AvnDead 7 (41,{31,37,127},24) := by
  apply avn_from_list (xs:=[127,37,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row91 : AvnDead 7 (41,{31,73,127},25) := by
  apply avn_from_list (xs:=[127,73,31]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row92 : AvnDead 7 (41,{37,61,127},25) := by
  apply avn_from_list (xs:=[127,61,37]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row93 : AvnDead 7 (41,{43,103},19) := by
  apply avn_from_list (xs:=[103,43]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row94 : AvnDead 7 (41,{43,103,127},26) := by
  apply avn_from_list (xs:=[127,103,43]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row95 : AvnDead 7 (41,{61,73},19) := by
  apply avn_from_list (xs:=[73,61]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row96 : AvnDead 7 (41,{61,73,127},26) := by
  apply avn_from_list (xs:=[127,73,61]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row98 : AvnDead 7 (53,{7,61,67,127},29) := by
  apply avn_from_list (xs:=[127,67,61,7]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row99 : AvnDead 7 (53,{13,17,31},20) := by
  apply avn_from_list (xs:=[31,17,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row100 : AvnDead 7 (53,{13,17,31,127},27) := by
  apply avn_from_list (xs:=[127,31,17,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row103 : AvnDead 7 (53,{13,17,127},22) := by
  apply avn_from_list (xs:=[127,17,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row104 : AvnDead 7 (53,{13,31,67},22) := by
  apply avn_from_list (xs:=[67,31,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row107 : AvnDead 7 (53,{13,61,73,127},30) := by
  apply avn_from_list (xs:=[127,73,61,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row108 : AvnDead 7 (53,{13,67,127},24) := by
  apply avn_from_list (xs:=[127,67,13]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row109 : AvnDead 7 (53,{17,31,103},23) := by
  apply avn_from_list (xs:=[103,31,17]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row113 : AvnDead 7 (53,{17,103,127},25) := by
  apply avn_from_list (xs:=[127,103,17]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row116 : AvnDead 7 (53,{53},13) := by
  apply avn_from_list (xs:=[53]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row117 : AvnDead 7 (53,{53,127},20) := by
  apply avn_from_list (xs:=[127,53]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row118 : AvnDead 7 (53,{61,73,103,127},33) := by
  apply avn_from_list (xs:=[127,103,73,61]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row119 : AvnDead 7 (53,{67,103},20) := by
  apply avn_from_list (xs:=[103,67]) (fuel:=2)
  · decide +kernel
  decide +kernel

theorem avn_row120 : AvnDead 7 (53,{67,103,127},27) := by
  apply avn_from_list (xs:=[127,103,67]) (fuel:=2)
  · decide +kernel
  decide +kernel

#print axioms avn_row0
#print axioms avn_row4
#print axioms avn_row7
#print axioms avn_row8
#print axioms avn_row9
#print axioms avn_row10
#print axioms avn_row11
#print axioms avn_row12
#print axioms avn_row14
#print axioms avn_row15
#print axioms avn_row16
#print axioms avn_row17
#print axioms avn_row18
#print axioms avn_row22
#print axioms avn_row23
#print axioms avn_row24
#print axioms avn_row26
#print axioms avn_row27
#print axioms avn_row28
#print axioms avn_row29
#print axioms avn_row31
#print axioms avn_row32
#print axioms avn_row33
#print axioms avn_row36
#print axioms avn_row37
#print axioms avn_row38
#print axioms avn_row39
#print axioms avn_row40
#print axioms avn_row41
#print axioms avn_row43
#print axioms avn_row44
#print axioms avn_row45
#print axioms avn_row46
#print axioms avn_row47
#print axioms avn_row50
#print axioms avn_row51
#print axioms avn_row52
#print axioms avn_row53
#print axioms avn_row55
#print axioms avn_row57
#print axioms avn_row61
#print axioms avn_row62
#print axioms avn_row63
#print axioms avn_row64
#print axioms avn_row68
#print axioms avn_row69
#print axioms avn_row70
#print axioms avn_row72
#print axioms avn_row73
#print axioms avn_row74
#print axioms avn_row76
#print axioms avn_row77
#print axioms avn_row78
#print axioms avn_row81
#print axioms avn_row85
#print axioms avn_row86
#print axioms avn_row87
#print axioms avn_row89
#print axioms avn_row91
#print axioms avn_row92
#print axioms avn_row93
#print axioms avn_row94
#print axioms avn_row95
#print axioms avn_row96
#print axioms avn_row98
#print axioms avn_row99
#print axioms avn_row100
#print axioms avn_row103
#print axioms avn_row104
#print axioms avn_row107
#print axioms avn_row108
#print axioms avn_row109
#print axioms avn_row113
#print axioms avn_row116
#print axioms avn_row117
#print axioms avn_row118
#print axioms avn_row119
#print axioms avn_row120

end FiveSeedForest
