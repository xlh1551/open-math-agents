import Solidago53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def sprx73 : SliEntry := ((3,1,2,2,5),sgoHigh73)

def sprx76 : SliEntry := ((3,3,0,5,2),sgoHigh76)

def sprx80 : SliEntry := ((3,3,5,1,1),sgoHigh80)

def sprx81 : SliEntry := ((3,4,2,1,3),sgoHigh81)

def sprx82 : SliEntry := ((3,6,1,2,1),sgoHigh82)

def sprx83 : SliEntry := ((3,6,2,2,0),sgoHigh83)

def sprx84 : SliEntry := ((3,6,3,0,1),sgoHigh84)

def sprx72 : SliEntry := ((2,5,4,0,2),sgoHigh72)

def sprxCases : List SliEntry := [sprx73,sprx76,sprx80,sprx81,sprx82,sprx83,sprx84,sprx72]

def sprxPairs : List (ChvVector × ℕ) := [
  ((3,1,3,2,4),64), ((3,2,3,2,3),62), ((3,3,2,3,2),61),
  ((3,3,3,3,1),59), ((3,3,4,1,2),58)]

def sprxHigh (h : ChvVector) : Prop :=
  58 ≤ fmtBits h ∧ fmtBits h ≤ 73 ∧
    (h.1 = 3 → (h,fmtBits h) ∈ sprxPairs) ∧
    (fmtBits h = 73 → h = (0,0,3,5,5))

/-- Silene53 bounds the first charge. Each relevant high group already
satisfies the goal or has all its masks covered by the eight tests. -/
theorem sprx_cover : ∀ z ∈ sgoHighGroups, z.1.1 ≤ 3 →
    sprxHigh z.1 ∨ ∀ A ∈ z.2, ∃ y ∈ sprxCases, y.1 = z.1 ∧ A ∈ y.2 := by
  unfold sprxHigh
  decide +kernel

theorem sprx_ready_73 : sliReady sprx73 := by
  unfold sliReady
  decide +kernel

theorem sprx_ready_76 : sliReady sprx76 := by
  unfold sliReady
  decide +kernel

theorem sprx_ready_80 : sliReady sprx80 := by
  unfold sliReady
  decide +kernel

theorem sprx_ready_81 : sliReady sprx81 := by
  unfold sliReady
  decide +kernel

#print axioms sprx_cover
#print axioms sprx_ready_73
#print axioms sprx_ready_76
#print axioms sprx_ready_80
#print axioms sprx_ready_81

end FiveSeedForest
