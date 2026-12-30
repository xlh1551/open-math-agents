import Ajuga53Interval
import Ajuga53Residue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

/-- Only a necessary congruence is used. The normalization at h=k is
guarded by exact divisibility of the current unreduced denominator. -/
def ajuCut (j h k x y : ℕ) : Bool :=
  h.blt k || decide (¬Nat.ModEq 3 (acrM*y*2^(5+h)) (2^60*x)) ||
    decide (h = k ∧ 2^(55-j) ∣ y ∧ ¬Nat.ModEq 1536 (acrM*(y/2^(55-j))) (2^(j-h)*x))

def ajuDivisors : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,67,71,73,79,83,89,97,101,
   103,107,109,113,127,131,137,139,151,167,173,179,197,199,211,223,227,
   229,241,263,269,277,283,311,317,331,353,409,421,449,457,487,499,523,
   563,569,593,607,613,641,659,691,709,751,877,883,929,941,977,1033,1049,
   1123,1151,1201,1303,1327,1423,1427,1543,1607,1747,1933,2137,2591,2633,
   2741,2749,3011,3539,4217,4261,4547,4643,4657,5689,10589,16657]

def ajuSieve (p : ℕ) : Bool :=
  ajuDivisors.any fun d => decide (p%d = 0 ∧ 1 < d ∧ d < p)

abbrev AjuSearch := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool

/-- Oxalis supplies the exact cost i and the entire shift t. Discard
impossible child states before generating further odd products. -/
def ajuChild (go : AjuSearch) (j h k x y : ℕ) (J : List ℕ) (i t : ℕ) : Bool :=
  let p := t-1
  let next := ord53Next k p
  (p%6 != 1) || ajuCut (j-i) (h-1) next (x*p) (y*t) || ajuSieve p ||
    go t (j-i) (h-1) next (x*p) (y*t) (orrFree p J)

/-- A true result certifies rejection. Unresolved nodes at zero fuel
and states without a justified finite upper bound return false. -/
def ajuNode : ℕ → AjuSearch
  | 0 => fun _ _ _ _ _ _ _ => false
  | f+1 => fun L j h k x y J =>
    let lo := ajuLow L h k x y
    let top := ajuTop h k x y
    ajuReady h x y && (decide (top ≤ lo) ||
      oxsVisit (ajuChild (ajuNode f) j h k x y J) J lo top (j-h+1))

/-- Split only the first ordered step. The two parts are determined
by the parity of the quotient of the least prime by 2772. -/
def ajuSide (p : ℕ) := p/2772%2

theorem aju_side (p : ℕ) : ajuSide p = 0 ∨ ajuSide p = 1 := by
  unfold ajuSide
  omega

def ajuFirst (s f : ℕ) : AjuSearch := fun L j h k x y J =>
  let lo := ajuLow L h k x y
  let top := ajuTop h k x y
  ajuReady h x y && (decide (top ≤ lo) ||
    oxsVisit (fun i t => (ajuSide (t-1) != s) ||
      ajuChild (ajuNode f) j h k x y J i t) J lo top (j-h+1))

def ajuReserve (k f s : ℕ) : NglFinish := fun j x y J =>
  (List.range (j-k)).all fun a =>
    ajuCut j (k+1+a) (k+1) x y || ajuFirst s f 58000 j (k+1+a) (k+1) x y J

#print axioms aju_side

end FiveSeedForest
