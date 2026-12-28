import Teucrium53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def thlA : SliEntry := ((1, 3, 6, 2, 1), [[2887, 8191, 1291, 1087, 607, 211, 157, 151, 127, 67, 43, 37, 31, 7]])

def thlB : SliEntry := ((1, 7, 2, 1, 2), [[151, 631, 8191, 2311, 1087, 577, 271, 607, 157, 67, 43, 31, 7], [5167, 631, 127, 8191, 3391, 577, 271, 607, 157, 67, 43, 31, 7]])

def thlC : SliEntry := ((1, 7, 2, 1, 2), [[151, 631, 127, 8191, 3391, 2311, 1087, 607, 157, 67, 43, 31, 7]])

def thlD : SliEntry := ((1, 7, 2, 1, 2), [[1291, 10111, 127, 8191, 3391, 1087, 577, 271, 607, 157, 67, 43, 31, 7]])


def thlCases : List SliEntry := [thlA,thlB,thlC,thlD]

/-- Only five original masks at the two endpoint vectors pass the
supplier test. Retain each without removing any of its keys. -/
theorem thl_cover : ∀ z ∈ sgoHighGroups,
    (z.1 = (1,3,6,2,1) ∨ z.1 = (1,7,2,1,2)) →
    ∀ A ∈ z.2, teuCheck z.1 A = true →
      ∃ y ∈ thlCases, y.1 = z.1 ∧ A ∈ y.2 := by
  decide +kernel

#print axioms thl_cover

end FiveSeedForest
