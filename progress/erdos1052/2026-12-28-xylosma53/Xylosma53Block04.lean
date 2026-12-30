import Xylosma53Block03

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def xylState04 : XylState := (12,4622,641115711209849519658730060480379444012034785948279076344905136551299,640608731993732648163202629332101670796374086938908844608679789461504,[4621,2503,1213,421,17,43,53,73,127,1087,3391,8191,487,823,2143,4327])

theorem xyl_check04 : xylPart [xylState03] xylState04 = true := by
  decide +kernel

theorem xyl_block04 : xylFull xylState04 = true := by
  refine xyl_part ?_ xyl_check04
  intro y ym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ym
  rw [ym]
  exact xyl_block03

#print axioms xyl_check04
#print axioms xyl_block04

end FiveSeedForest
