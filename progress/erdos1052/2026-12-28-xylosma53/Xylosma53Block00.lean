import Xylosma53Cut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def xylState00 : XylState := (6,15584,436686626417694983912223164556559189124114055271984919401440193165106583606099418732890890751,436639110101164797880958070023715712753451951612029889315692574412859523269914236390224166912,[15583,9343,6781,2503,1213,421,17,127,1087,8191,823,2143,4327,5503,9241,13567])

theorem xyl_block00 : xylFull xylState00 = true := by decide +kernel

#print axioms xyl_block00

end FiveSeedForest
