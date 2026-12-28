import Spiraea53Tables

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sprx_73 : paeCheck paePlain 0 false sprx73.1 sprx73.2 = true := by
  decide +kernel

theorem sprx_76 : paeCheck paePlain 0 false sprx76.1 sprx76.2 = true := by
  decide +kernel

theorem sprx_80 : paeCheck paePlain 0 false sprx80.1 sprx80.2 = true := by
  decide +kernel

theorem sprx_81 : paeCheck paePlain 0 false sprx81.1 sprx81.2 = true := by
  decide +kernel

theorem sprx_82 : paeCheck paePlain 0 false sprx82.1 sprx82.2 = true := by
  decide +kernel

theorem sprx_83 : paeCheck paePlain 0 false sprx83.1 sprx83.2 = true := by
  decide +kernel

theorem sprx_84 : paeCheck paePlain 0 false sprx84.1 sprx84.2 = true := by
  decide +kernel

theorem sprx_72 : paeCheck paePlain 0 false sprx72.1 sprx72.2 = true := by
  decide +kernel

theorem sprx_checks : ∀ z ∈ sprxCases, paeCheck paePlain 0 false z.1 z.2 = true := by
  simp only [sprxCases, List.forall_mem_cons]
  exact ⟨sprx_73, sprx_76, sprx_80, sprx_81, sprx_82, sprx_83, sprx_84, sprx_72, by simp⟩

#print axioms sprx_73
#print axioms sprx_76
#print axioms sprx_80
#print axioms sprx_81
#print axioms sprx_82
#print axioms sprx_83
#print axioms sprx_84
#print axioms sprx_72
#print axioms sprx_checks

end FiveSeedForest
