import Xanthium53Search

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n k : ℕ} {S : Finset ℕ}

def xntTest (k : ℕ) : Bool := xntRun k 0 wmwA wmwB wmwPool

theorem xnt_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (ok : xntTest k = true) :
    k < (anchorForest n S \ wmwKeys).card ∧
    k + 20 < (insert 2 (sourceForest n S 2)).card := by
  obtain ⟨ready, special, _, low, high, count⟩ := wmw_complete D large cost at60
  have enough : k < (anchorForest n S \ wmwKeys).card := by
    by_contra! short
    exact xnt_search D k ready special (fun q _ => Nat.zero_le q) short
      wmw_price.1 low high ok
  exact ⟨enough, by omega⟩

theorem xnt_example : xntTest 6 = true := by decide +kernel

#print axioms xnt_complete
#print axioms xnt_example

end FiveSeedForest
