import Xylosma53Parity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {lo hi cap : ℕ} {left right : WlfVisit}

/-- Pointwise implications pass through all tested doubles. -/
theorem xyl_double (step : ∀ q B, left q B = true → right q B = true)
    (f x : ℕ) (R : List ℕ) (ok : wlfDouble lo hi left f x R = true) :
    wlfDouble lo hi right f x R = true := by
  induction f generalizing x with
  | zero => exact ok
  | succ f ih =>
    rw [wlfDouble, Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ok ⊢
    exact ok.imp_right (fun h => ⟨h.1.imp_right (step _ _), ih _ h.2⟩)

/-- Pointwise implications pass through the subset enumeration. -/
theorem xyl_select (step : ∀ q B, left q B = true → right q B = true)
    (pool : List ℕ) (x : ℕ) (R : List ℕ) (ok : wlfSelect cap left pool x R = true) :
    wlfSelect cap right pool x R = true := by
  induction pool generalizing x R with
  | nil => exact step x R ok
  | cons p pool ih =>
    change (wlfSelect cap left pool x (p::R) &&
      (decide (cap < x*p) || wlfSelect cap left pool (x*p) R)) = true at ok
    change (wlfSelect cap right pool x (p::R) &&
      (decide (cap < x*p) || wlfSelect cap right pool (x*p) R)) = true
    rw [Bool.and_eq_true, Bool.or_eq_true] at ok ⊢
    exact ⟨ih _ _ ok.1, ok.2.imp_right (ih _ _)⟩

theorem xyl_mono (step : ∀ q B, left q B = true → right q B = true)
    (pool : List ℕ) (ok : wlfRun lo hi pool left = true) :
    wlfRun lo hi pool right = true :=
  xyl_select (left := wlfDouble lo hi left 48) (right := wlfDouble lo hi right 48)
    (fun x R => xyl_double step 48 x R) pool 2 [] ok

#print axioms xyl_double
#print axioms xyl_select
#print axioms xyl_mono

end FiveSeedForest
