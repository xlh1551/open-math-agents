import EdraianthusTables
import EdraianthusSearch

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 180000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem edw_check_low2 : edwSearch true (0,3,3,3,2) eclLow2 edwLow2 = false := by
  decide +kernel

theorem edw_no_low2 : eclSearch true (0,3,3,3,2) (eclRows true {67,151,211,271,631,1087,2887,3391,10111,13567}) ≠ true := by
  have eq : eclRows true {67,151,211,271,631,1087,2887,3391,10111,13567} = eclLow2 := by decide +kernel
  rw [eq]
  intro pass
  exact Bool.false_ne_true (edw_check_low2.symm.trans (edw_search edw_low2 (by decide +kernel) pass))

#print axioms edw_check_low2
#print axioms edw_no_low2

end FiveSeedForest
