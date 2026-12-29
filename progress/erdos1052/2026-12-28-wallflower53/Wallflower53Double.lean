import Wallflower53Subsets

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {lo hi m i x : ℕ} {visit : WlfVisit} {R : List ℕ}

/-- Explore the successive doubles of one subset product. Exhausting
the recursion budget before exceeding the interval is a failed check. -/
def wlfDouble (lo hi : ℕ) (visit : WlfVisit) : ℕ → WlfVisit
  | 0, x, _ => decide (hi+1 < x)
  | f+1, x, R => decide (hi+1 < x) ||
      ((decide (x ≤ lo) || !wlfFilter (x-1) || visit (x-1) R) &&
        wlfDouble lo hi visit f (2*x) R)

theorem wlf_double (f : ℕ) (low : lo ≤ m) (high : m ≤ hi)
    (eq : x * 2^i = m+1) (pass : wlfFilter m = true)
    (test : wlfDouble lo hi visit f x R = true) : visit m R = true := by
  induction f generalizing x i with
  | zero =>
    have size : x ≤ m+1 :=
      Nat.le_of_dvd (Nat.succ_pos m) ⟨2^i, eq.symm⟩
    rw [wlfDouble, decide_eq_true_eq] at test
    omega
  | succ f ih =>
    have size : x ≤ m+1 :=
      Nat.le_of_dvd (Nat.succ_pos m) ⟨2^i, eq.symm⟩
    rw [wlfDouble, decide_eq_false (by omega : ¬hi+1 < x), Bool.false_or,
      Bool.and_eq_true] at test
    cases i with
    | zero =>
      rw [pow_zero, mul_one] at eq
      simpa only [eq, Nat.add_sub_cancel, decide_eq_false (by omega : ¬m+1 ≤ lo),
        pass, Bool.not_true, Bool.false_or] using test.1
    | succ i =>
      apply ih (i := i) (x := 2*x) _ test.2
      rw [pow_succ] at eq
      calc
        _ = x * (2^i * 2) := by ring
        _ = _ := eq

#print axioms wlf_double

end FiveSeedForest
