import EdraianthusTables
import EdraianthusSearch

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 180000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem edw_check_low3 : edwSearch true (0,3,3,3,2) eclLow3 edwLow3 = false := by
  decide +kernel

theorem edw_no_low3 : eclSearch true (0,3,3,3,2) (eclRows true {67,151,211,271,631,1087,3001,3391,13567}) ≠ true := by
  have eq : eclRows true {67,151,211,271,631,1087,3001,3391,13567} = eclLow3 := by decide +kernel
  rw [eq]
  intro pass
  exact Bool.false_ne_true (edw_check_low3.symm.trans (edw_search edw_low3 (by decide +kernel) pass))

#print axioms edw_check_low3
#print axioms edw_no_low3

end FiveSeedForest
