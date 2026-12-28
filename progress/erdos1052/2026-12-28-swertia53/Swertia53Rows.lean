import Swertia53Transfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def swxL39 : SliEntry := ((1,3,5,4,0),sgoLow39)
def swxH20 : SliEntry := ((0,5,5,3,0),sgoHigh20)
def swxH24 : SliEntry := ((0,8,1,4,0),sgoHigh24)
def swxH37 : SliEntry := ((1,3,5,4,0),sgoHigh37)
def swxH49 : SliEntry := ((1,6,1,5,0),sgoHigh49)
def swxH51 : SliEntry := ((1,6,3,3,0),sgoHigh51)
def swxH66 : SliEntry := ((2,4,1,6,0),sgoHigh66)

def swxLow : List SliEntry := [swxL39]
def swxHigh : List SliEntry := [swxH20, swxH24, swxH37, swxH49, swxH51, swxH66]

def swxCases (b : Bool) := if b then swxLow else swxHigh

theorem swx_last (b : Bool) : ∀ z ∈ sgoGroups b,
    z.1.1 ≤ 2 → z ∉ swxCases b → 1 ≤ z.1.2.2.2.2 := by
  cases b <;> decide +kernel

#print axioms swx_last

end FiveSeedForest
