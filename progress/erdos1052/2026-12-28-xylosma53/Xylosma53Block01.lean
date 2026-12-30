import Xylosma53Block00

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def xylState01 : XylState := (6,16382,459049196390185556790484993813835338320099617494088748297182301497632737345281048467142763357,458997811965944668819677560519026617449117676546988812036041821998938957277190388895319064576,[16381,9343,6781,2503,1213,421,17,127,1087,487,823,2143,4327,5503,9241,13567])

theorem xyl_block01 : xylFull xylState01 = true := by decide +kernel

#print axioms xyl_block01

end FiveSeedForest
