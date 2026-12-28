import Swertia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def tcxL00 : SliEntry := ((0,0,7,3,3),sgoLow00)
def tcxL14 : SliEntry := ((0,3,8,0,2),sgoLow14)
def tcxL26 : SliEntry := ((0,8,0,3,2),sgoLow26)
def tcxL27 : SliEntry := ((0,9,1,2,1),sgoLow27)
def tcxL48 : SliEntry := ((2,2,4,3,2),sgoLow48)
def tcxL49 : SliEntry := ((2,3,1,3,4),sgoLow49)
def tcxL50 : SliEntry := ((2,3,3,1,4),sgoLow50)
def tcxL51 : SliEntry := ((2,3,4,1,3),sgoLow51)
def tcxL52 : SliEntry := ((2,5,3,2,1),sgoLow52)
def tcxL24 : SliEntry := ((0,6,5,1,1),sgoLow24)
def tcxL47 : SliEntry := ((1,7,3,1,1),sgoLow47)
def tcxH45 : SliEntry := ((1,4,6,0,2),sgoHigh45)
def tcxH71 : SliEntry := ((2,5,3,2,1),sgoHigh71)
def tcxL43 : SliEntry := ((1,4,5,2,1),sgoLow43)
def tcxL46 : SliEntry := ((1,7,2,1,2),sgoLow46)
def tcxH48 : SliEntry := ((1,5,4,2,1),sgoHigh48)
def tcxH61 : SliEntry := ((2,2,6,1,2),sgoHigh61)

def tcxLow : List SliEntry := [tcxL00, tcxL14, tcxL26, tcxL27, tcxL48, tcxL49, tcxL50, tcxL51, tcxL52, tcxL24, tcxL47, tcxL43, tcxL46]
def tcxHigh : List SliEntry := [tcxH45, tcxH71, tcxH48, tcxH61]

def tcxCases (b : Bool) := if b then tcxLow else tcxHigh

theorem tcx_rows (b : Bool) : ∀ z ∈ sgoGroups b, z.1.1 ≤ 2 → 1 ≤ z.1.2.2.2.2 →
    (fmtBits z.1 = 57 → b = true) → z ∉ tcxCases b →
    z.1.2.1 ≤ 7 ∧ z.1.2.2.1 ≤ 6 ∧ 59 ≤ fmtBits z.1 ∧
    (b = true → z.1.1 ≤ 1 ∧ 60 ≤ fmtBits z.1) ∧
    (fmtBits z.1 = 59 → b = false ∧
      (z.1 = (1,3,6,2,1) ∨ z.1 = (1,7,2,1,2)) ∧
      ∀ A ∈ z.2, 7 ∈ A ∧ 31 ∈ A ∧ 43 ∈ A ∧ 67 ∈ A ∧ 157 ∈ A ∧ 607 ∈ A) := by
  cases b <;> decide +kernel

#print axioms tcx_rows

end FiveSeedForest
