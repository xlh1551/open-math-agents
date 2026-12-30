import Xylosma53Block02

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def xylState03 : XylState := (11,5504,3528059758787801906681991522823528080398227427073379757126012966441798397,3525910460893504495490267271843887596063242974511754280726173561196118016,[5503,4327,2143,823,487,8191,3391,1087,127,73,53,17,421,1213,2503,4621])

theorem xyl_check03 : xylPart [xylState02] xylState03 = true := by
  decide +kernel

theorem xyl_block03 : xylFull xylState03 = true := by
  refine xyl_part ?_ xyl_check03
  intro y ym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ym
  rw [ym]
  exact xyl_block02

#print axioms xyl_check03
#print axioms xyl_block03

end FiveSeedForest
