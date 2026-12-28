import Silene53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sli_a : paeCheck paePlain 2 false sliA.1 sliA.2 = true := by
  decide +kernel

theorem sli_b : paeCheck paePlain 2 false sliB.1 sliB.2 = true := by
  decide +kernel

theorem sli_d : paeCheck paePlain 2 false sliD.1 sliD.2 = true := by
  decide +kernel

theorem sli_e : paeCheck paePlain 2 false sliE.1 sliE.2 = true := by
  decide +kernel

theorem sli_f : paeCheck paePlain 2 false sliF.1 sliF.2 = true := by
  decide +kernel

theorem sli_g : paeCheck paePlain 2 false sliG.1 sliG.2 = true := by
  decide +kernel

theorem sli_h : paeCheck paePlain 2 false sliH.1 sliH.2 = true := by
  decide +kernel

#print axioms sli_a
#print axioms sli_b
#print axioms sli_d
#print axioms sli_e
#print axioms sli_f
#print axioms sli_g
#print axioms sli_h

end FiveSeedForest
