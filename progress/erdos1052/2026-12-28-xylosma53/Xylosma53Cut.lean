import Xylosma53Mono

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

abbrev XylState := ℕ × ℕ × ℕ × ℕ × List ℕ

def xylFull (x : XylState) : Bool :=
  xntRun x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- A separately checked continuation can be accepted as soon as
all five parameters of the current call match it. -/
def xylRun (cuts : List XylState) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, a, b, _ => decide ((wcrScale+1)*b < a*wcrScale)
  | k+1, start, a, b, pool =>
    decide ((k+1,start,a,b,pool) ∈ cuts) ||
      (decide ((wcrScale+1)*b < a*wcrScale) &&
        (decide (xntHi wcrScale a b (k+1) < max start (wcrLo wcrScale a b)) ||
          wlfRun (max start (wcrLo wcrScale a b)) (xntHi wcrScale a b (k+1)) pool
            (fun q B => decide (901 ∣ q+1 ∧ q%8 ≠ 3) ||
              xylRun cuts k (q+1) (a*q) (b*(q+1)) (q::B))))

theorem xyl_run {cuts : List XylState} (prior : ∀ x ∈ cuts, xylFull x = true)
    (k start a b : ℕ) (pool : List ℕ)
    (ok : xylRun cuts k start a b pool = true) :
    xntRun k start a b pool = true := by
  induction k generalizing start a b pool with
  | zero => exact ok
  | succ k ih =>
    rw [xylRun, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with hit | pass
    · exact prior _ hit
    rw [xntRun, Bool.and_eq_true, Bool.or_eq_true]
    rw [Bool.and_eq_true, Bool.or_eq_true] at pass
    refine ⟨pass.1, pass.2.imp_right ?_⟩
    intro sub
    refine xyl_mono ?_ pool sub
    intro q B yes
    rw [Bool.or_eq_true] at yes ⊢
    exact yes.imp_right (ih _ _ _ _)

def xylPart (cuts : List XylState) (x : XylState) : Bool :=
  xylRun cuts x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem xyl_part {cuts : List XylState} {x : XylState}
    (prior : ∀ y ∈ cuts, xylFull y = true) (ok : xylPart cuts x = true) :
    xylFull x = true := xyl_run prior _ _ _ _ _ ok

#print axioms xyl_run
#print axioms xyl_part

end FiveSeedForest
