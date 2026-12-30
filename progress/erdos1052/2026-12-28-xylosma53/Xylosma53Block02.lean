import Xylosma53Block01

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def xylState02 : XylState := (7,13568,28023270642218763005340638167012718290708724589102542475867303674844804184438132499062497,28018423389448459822956755006655269042187625231778098647054194970024353392576632211898368,[13567,9241,5503,4327,2143,823,487,8191,1087,127,17,421,1213,2503,6781,9343])

theorem xyl_check02 : xylPart [xylState00,xylState01] xylState02 = true := by
  decide +kernel

theorem xyl_block02 : xylFull xylState02 = true := by
  refine xyl_part ?_ xyl_check02
  intro y ym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ym
  rcases ym with rfl | rfl
  · exact xyl_block00
  · exact xyl_block01

#print axioms xyl_check02
#print axioms xyl_block02

end FiveSeedForest
