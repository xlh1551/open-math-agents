import CastorExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

-- Within FiveNoFive.Data only the lower bound on e is required here.
theorem ctl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    4 ≤ oddCost S (sourceForest n S 2) := by
  have prior : 3 ≤ oddCost S (sourceForest n S 2) := (avn_complete D large).1
  have stricter := ctl_exclude D large
  omega

#print axioms ctl_complete

end FiveSeedForest
