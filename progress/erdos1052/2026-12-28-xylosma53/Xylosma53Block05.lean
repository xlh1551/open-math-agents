import Xylosma53Block04

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def xylState05 : XylState := (15,2144,12810105501652016821901380474902433606783967159792393403999,12789139847941629330479054608791856328403691182159441166336,[2143,823,487,313,8191,3391,2311,1087,127,73,53,43,17,421,541,1213])

theorem xyl_check05 : xylPart [xylState04] xylState05 = true := by
  decide +kernel

theorem xyl_block05 : xylFull xylState05 = true := by
  refine xyl_part ?_ xyl_check05
  intro y ym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ym
  rw [ym]
  exact xyl_block04

#print axioms xyl_check05
#print axioms xyl_block05

end FiveSeedForest
