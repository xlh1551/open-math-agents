import EdraianthusTables
import EdraianthusSearch

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 180000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem edw_check_low1 : edwSearch true (0,3,3,3,2) eclLow1 edwLow1 = false := by
  decide +kernel

theorem edw_no_low1 : eclSearch true (0,3,3,3,2) (eclRows true {67,151,157,607,631,1087,1801,3391,4027}) ≠ true := by
  have eq : eclRows true {67,151,157,607,631,1087,1801,3391,4027} = eclLow1 := by decide +kernel
  rw [eq]
  intro pass
  exact Bool.false_ne_true (edw_check_low1.symm.trans (edw_search edw_low1 (by decide +kernel) pass))

#print axioms edw_check_low1
#print axioms edw_no_low1

end FiveSeedForest
