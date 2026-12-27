import EdraianthusTables
import EdraianthusSearch

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 180000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem edw_check_low6 : edwSearch true (1,4,3,1,2) eclLow6 edwLow6 = false := by
  decide +kernel

theorem edw_no_low6 : eclSearch true (1,4,3,1,2) (eclRows true {37,43,67,151,157,607,631,1087,2311,13567}) ≠ true := by
  have eq : eclRows true {37,43,67,151,157,607,631,1087,2311,13567} = eclLow6 := by decide +kernel
  rw [eq]
  intro pass
  exact Bool.false_ne_true (edw_check_low6.symm.trans (edw_search edw_low6 (by decide +kernel) pass))

#print axioms edw_check_low6
#print axioms edw_no_low6

end FiveSeedForest
