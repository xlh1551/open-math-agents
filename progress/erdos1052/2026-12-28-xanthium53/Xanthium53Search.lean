import Xanthium53Range

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {n a b start : ℕ} {S W : Finset ℕ} {pool : List ℕ}

/-- The first argument is an upper bound for the remaining cardinality.
At zero a strict gap already excludes the only possible completion. -/
def xntRun : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, a, b, _ => decide ((wcrScale+1)*b < a*wcrScale)
  | k+1, start, a, b, pool =>
    decide ((wcrScale+1)*b < a*wcrScale) &&
      (decide (xntHi wcrScale a b (k+1) < max start (wcrLo wcrScale a b)) ||
        wlfRun (max start (wcrLo wcrScale a b)) (xntHi wcrScale a b (k+1)) pool
          (fun q B => decide (901 ∣ q+1 ∧ q%8 ≠ 3) ||
            xntRun k (q+1) (a*q) (b*(q+1)) (q::B)))

theorem xnt_nonempty (bp : 0 < b) (gap : (wcrScale+1)*b < a*wcrScale)
    (high : (a:ℚ)/b * arnRatio W ≤ vsaDelta) : W.Nonempty := by
  by_contra empty
  rw [not_nonempty_iff_eq_empty.mp empty, show arnRatio ∅ = 1 from prod_empty,
    mul_one, wcr_scale.2] at high
  exact (wcr_gap wcr_scale.1 bp gap).not_ge high

theorem xnt_search (D : Data n S) (k : ℕ) (ready : vltReady n S W pool.toFinset)
    (special : wmwSpecial W) (floor : ∀ q ∈ W, start ≤ q)
    (cap : W.card ≤ k) (bp : 0 < b)
    (low : 1/vsaDelta ≤ (a:ℚ)/b * arnRatio W)
    (high : (a:ℚ)/b * arnRatio W ≤ vsaDelta)
    (ok : xntRun k start a b pool = true) : False := by
  induction k generalizing W pool start a b with
  | zero =>
    rw [xntRun, decide_eq_true_eq] at ok
    exact (card_pos.mpr (xnt_nonempty bp ok high)).not_ge cap
  | succ k ih =>
    rw [xntRun, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
    obtain ⟨gap, test⟩ := ok
    have nonempty := xnt_nonempty bp gap high
    let m := W.min' nonempty
    have mm : m ∈ W := min'_mem W nonempty
    have least : ∀ q ∈ W, m ≤ q := fun q h => min'_le W q h
    obtain ⟨lo, hi⟩ := xnt_range D ready mm least (floor m mm) cap bp gap low high
    have checked := test.resolve_left (not_lt_of_ge (lo.trans hi))
    obtain ⟨B, pass, step, next, price⟩ := wlf_complete D ready mm least lo hi checked
    rw [Bool.or_eq_true, decide_eq_true_eq] at pass
    rcases pass with ⟨both, bad⟩ | run
    · exact bad (special m mm both)
    have size : (W.erase m).card ≤ k := by
      have := card_erase_add_one mm
      omega
    have rest : wmwSpecial (W.erase m) :=
      fun q qm => special q (mem_of_mem_erase qm)
    rw [←wcr_update a b m W price] at low high
    exact ih step rest next size (Nat.mul_pos bp (Nat.succ_pos m)) low high run

#print axioms xnt_nonempty
#print axioms xnt_search

end FiveSeedForest
