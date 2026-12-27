import EdraianthusTables
import EdraianthusSearch

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 180000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem edw_check_high1 : edwSearch false (1,4,3,1,2) eclHigh1 edwHigh1 = false := by
  decide +kernel

theorem edw_no_high1 : eclSearch false (1,4,3,1,2) (eclRows false {43,151,157,271,607,631,2311,3391,5167}) ≠ true := by
  have eq : eclRows false {43,151,157,271,607,631,2311,3391,5167} = eclHigh1 := by decide +kernel
  rw [eq]
  intro pass
  exact Bool.false_ne_true (edw_check_high1.symm.trans (edw_search edw_high1 (by decide +kernel) pass))

#print axioms edw_check_high1
#print axioms edw_no_high1

end FiveSeedForest
