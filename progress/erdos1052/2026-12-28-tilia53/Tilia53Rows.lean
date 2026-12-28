import Thymus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def tlxR : SliEntry := ((0, 6, 4, 1, 2), [[1291, 5167, 3391, 8191, 157, 127, 1087, 607, 271, 67, 37, 7]])

def tlxS : SliEntry := ((0, 6, 4, 1, 2), [[2887, 3391, 2311, 8191, 157, 127, 1087, 607, 271, 67, 37, 7], [2887, 10111, 3391, 2311, 157, 127, 1087, 607, 271, 67, 37, 7]])

def tlxT : List ℕ := [211, 5167, 631, 151, 2311, 8191, 157, 127, 1087, 607, 271, 37, 7]

def tlxU : List ℕ := [8191, 3391, 2311, 607, 1087, 271, 211, 157, 127, 67, 43, 37, 31, 7]


def tlxCases (b : Bool) : List SliEntry := if b then [tlxR,tlxS] else []
def tlxMask (b : Bool) := if b then tlxT else tlxU
def tlxLimit (b : Bool) := if b then tlxT.toFinset else insert 13567 tlxU.toFinset

/-- Split off low masks 27, 28 and 44. -/
theorem tlx_rows (b : Bool) : ∀ A ∈ (tmxKeep b).2, A = tlxMask b ∨
    ∃ y ∈ tlxCases b, y.1 = (tmxKeep b).1 ∧ A ∈ y.2 := by
  cases b <;> decide +kernel

theorem tlx_keys (b : Bool) :
    {7,37,127,157,211,271,607,1087,2311,8191} ⊆ (tlxMask b).toFinset := by
  cases b <;> decide +kernel

/-- Any other selected key would either consume the supplier's last
available factor or exceed a support charge. -/
theorem tlx_extra (b : Bool) : ∀ p ∈ lotAvail b, p ∉ tlxLimit b →
    teuCheck (tmxKeep b).1 (p :: tlxMask b) = true →
    ∃ s ∈ crlLabels 53, s^(fmtGet (tmxKeep b).1 s + 1) ∣
      ∏ q ∈ insert p (tlxMask b).toFinset, (q+1) := by
  cases b <;> decide +kernel

#print axioms tlx_rows
#print axioms tlx_keys
#print axioms tlx_extra

end FiveSeedForest
