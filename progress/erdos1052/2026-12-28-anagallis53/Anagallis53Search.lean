import Ambrosia53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Of the h remaining ordinary primes, at least K are at least R.
The first upper endpoint charges all h at the minimum. The second
charges K at R and only the other h-K at the minimum. -/
def anxTop (K R h x y : ℕ) : ℕ :=
  let a := ajuU x*2^500
  let d := ajuV y*(2^500+1)
  let t := a*R^K
  let b := d*(R+1)^K
  let first := h*a/(a-d)
  if b < t then min first ((h-K)*t/(t-b)) else first

/-- K is the fixed large-prime reserve. The independent root counter k
starts at zero. A nonempty interval must keep the minimum below R.
Each permitted candidate is checked using direct shifted products. -/
def anxNode (K R : ℕ) (allow : ℕ → ℕ → Bool) : ℕ → AjuSearch
  | 0 => fun _ _ _ _ _ _ _ => false
  | f+1 => fun L j h k x y J =>
    let lo := orrBot L (ajuU x) (ajuV y)
    let top := anxTop K R h x y
    ajuReady h x y && (decide (top ≤ lo) ||
      (decide (top < R) &&
        oxsVisit (fun i t => !allow f (t-1) ||
          aliChild (anxNode K R allow f) j h k x y J i t) J lo top (j-h+1)))

/-- Enumerate every possible exact remaining count between K and j. -/
def anxReserve (K R f : ℕ)
    (gate : ℕ → ℕ → Bool) (permit : ℕ → ℕ → ℕ → ℕ → Bool) : NglFinish := fun j x y J =>
  (List.range (j+1-K)).all fun a =>
    let h := K+a
    Bool.not (gate x h) || ajuCut j h 0 x y ||
      anxNode K R (permit x h) f 58000 j h 0 x y J

def anxPart (K R f : ℕ)
    (gate : ℕ → ℕ → Bool) (permit : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  zzpRoot (anxReserve K R f gate permit) K R

variable {K R n L j h k x y p lo top : ℕ} {S Y O : Finset ℕ} {J : List ℕ}

/-- The large ordinary primes are tracked independently of the roots. -/
def anxState (K R n : ℕ) (S Y : Finset ℕ) (L j h k x y : ℕ) (J : List ℕ) : Prop :=
  ord53State n S Y L j h k x y J ∧
    K ≤ ((kdnOutside n S false \ Y).filter fun q => R ≤ q).card

theorem anx_keep (small : p < R) :
    ((O \ insert p Y).filter fun q => R ≤ q) =
      ((O \ Y).filter fun q => R ≤ q) := by
  rw [ord53_erase]
  ext q
  simp only [mem_filter,mem_erase]
  constructor
  · exact fun m => ⟨m.1.2,m.2⟩
  exact fun m => ⟨⟨(small.trans_le m.2).ne',m.1⟩,m.2⟩

theorem anx_step (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (state : anxState K R n S Y L j h k x y J) (pm : p ∈ kdnOutside n S false \ Y)
    (least : ∀ q ∈ kdnOutside n S false \ Y, p ≤ q)
    (bottom : lo ≤ p) (upper : p+1 ≤ top) (cap : top < R) :
    orrStep (kdnOutside n S false) Y J.toFinset S lo top (j-h+1) p ∧
      anxState K R n S (insert p Y) (p+1) (j-branchCost p) (h-1)
        (ord53Next k p) (x*p) (y*(p+1)) (orrFree p J) := by
  obtain ⟨step,next⟩ := ord53_step D large cost at60 state.1 pm least bottom upper
  refine ⟨step,next,?_⟩
  rw [anx_keep (by omega : p < R)]
  exact state.2

#print axioms anx_keep
#print axioms anx_step

end FiveSeedForest
