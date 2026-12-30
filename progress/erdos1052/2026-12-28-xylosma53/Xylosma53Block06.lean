import Xylosma53Block05

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def xylState06 : XylState := (22,0,172471459978933384214259527924884184877,170141183460469231731687303715884105728,[17,43,53,61,67,73,103,127,157,211,271,607,1087,2311,3391,8191])

theorem xyl_check06 : xylPart [xylState05] xylState06 = true := by
  decide +kernel

theorem xyl_block06 : xylFull xylState06 = true := by
  refine xyl_part ?_ xyl_check06
  intro y ym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ym
  rw [ym]
  exact xyl_block05

#print axioms xyl_check06
#print axioms xyl_block06

end FiveSeedForest
