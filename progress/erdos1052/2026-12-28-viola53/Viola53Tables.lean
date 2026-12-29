import Viola53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def vlaA : Finset ℕ := {43,2311,13567}
def vlaB : Finset ℕ := {127,271,1087,2311,8191}
def vlaC : Finset ℕ := {31,67,127,157,211,271,1087,2311,8191}

def vlaG : ℚ := 1000041/1000000
def vlaBeta : ℚ := 1000011/1000000 * lotTail

def vlaM (X : Finset ℕ) : ℚ := 3 * ((17 * aubOdd (crlLabels 53) X : ℕ) : ℚ)
def vlaT (X : Finset ℕ) (j : ℕ) : ℚ := 2^j / vlaM X

def vlaRows : List (ℕ × ℕ) := [(43,5503),(2311,4621),(4621,9241),(9241,18481)]
def vlaForced : Finset ℕ := {43,2311,13567,5503,4621,9241,18481}

theorem vla_chains : ∀ x ∈ vrbAllowed true, ∀ y ∈ vrbAllowed true,
    x.1 ⊆ y.1 → x.2 ⊆ y.2 → x ≠ y → vrbRank true y < vrbHeight true →
    x = ({17},vlaA) ∨ (x = ({17},vlaB) ∧ y = ({17},vlaC)) := by
  decide +kernel

theorem vla_sizes : ∀ row ∈ vlaRows, 43 ≤ row.1 ∧ vlaG ≤ llbBoost row.1 ∧
    vlaG ≤ llbFloor (row.1 * 2000) * llbBoost row.1 ∧
    vlaG ≤ llbFloor 146200 * llbBoost row.1 := by
  decide +kernel

theorem vla_single : ∀ row ∈ vlaRows, ∀ k ∈ eybKs,
    vlaG ≤ llbY (row.1*k-1) * llbBoost row.1 ∨ row.1*k-1 = row.2 ∨
    row.1*k-1 = 6793 ∨
    ∃ d ∈ [5,7,23,31,37], 2 ≤ d ∧ d < row.1*k-1 ∧ d ∣ row.1*k-1 := by
  decide +kernel

theorem vla_gaps : 0 < vlaG ∧
    llpRate 17 * (vlaBeta * vlaT vlaA 23) < vlaG * (lotTail * urtP vlaA) ∧
    (1700:ℚ)/1701 * arnRatio vlaA < vlaT vlaA 23 ∧
    arnRatio vlaForced < vlaT vlaA 23 ∧
    vlaBeta * vlaT vlaC 38 < lotTail * urtP (vlaC \ vlaB) * vlaT vlaB 22 := by
  decide +kernel

def vlaFits (X : Finset ℕ) (j : ℕ) : Prop :=
  0 < vlaM X ∧ vlaM X < 2^(j+1) ∧
  vlaBeta * 2^(j-1) * llpRate 17 < vlaM X * (lotTail * urtP X)

theorem vla_fits : vlaFits vlaA 23 ∧ vlaFits vlaB 22 ∧ vlaFits vlaC 38 := by
  unfold vlaFits
  decide +kernel

#print axioms vla_chains
#print axioms vla_sizes
#print axioms vla_single
#print axioms vla_gaps
#print axioms vla_fits

end FiveSeedForest
