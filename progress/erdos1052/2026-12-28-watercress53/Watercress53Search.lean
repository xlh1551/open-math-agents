import Watercress53Range

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n a b start : ℕ} {S W : Finset ℕ} {pool : List ℕ}

/-- True requires a strict gap at every prefix. A branch still
open when the depth allowance is exhausted returns false. -/
def wcrRun : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, start, a, b, pool =>
    decide ((wcrScale+1)*b < a*wcrScale) &&
      (decide (wcrHi wcrScale a b pool.length < max start (wcrLo wcrScale a b)) ||
        wlfRun (max start (wcrLo wcrScale a b)) (wcrHi wcrScale a b pool.length) pool
          (fun q B => wcrRun f (q+1) (a*q) (b*(q+1)) (q::B)))

theorem wcr_search (D : Data n S) (f : ℕ) (ready : vltReady n S W pool.toFinset)
    (floor : ∀ q ∈ W, start ≤ q) (bp : 0 < b)
    (low : 1/vsaDelta ≤ (a:ℚ)/b * arnRatio W)
    (high : (a:ℚ)/b * arnRatio W ≤ vsaDelta)
    (ok : wcrRun f start a b pool = true) : False := by
  induction f generalizing W pool start a b with
  | zero => simp only [wcrRun, Bool.false_eq_true] at ok
  | succ f ih =>
    rw [wcrRun, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
    obtain ⟨gap, test⟩ := ok
    have nonempty : W.Nonempty := by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty, show arnRatio ∅ = 1 from prod_empty,
        mul_one, wcr_scale.2] at high
      exact (wcr_gap wcr_scale.1 bp gap).not_ge high
    let m := W.min' nonempty
    have mm : m ∈ W := min'_mem W nonempty
    have least : ∀ q ∈ W, m ≤ q := fun q h => min'_le W q h
    obtain ⟨lo, hi⟩ := wcr_range D ready mm least (floor m mm) bp gap low high
    have checked := test.resolve_left (not_lt_of_ge (lo.trans hi))
    obtain ⟨B, pass, step, next, price⟩ := wlf_complete D ready mm least lo hi checked
    rw [←wcr_update a b m W price] at low high
    exact ih step next (Nat.mul_pos bp (Nat.succ_pos m)) low high pass

#print axioms wcr_search

end FiveSeedForest
