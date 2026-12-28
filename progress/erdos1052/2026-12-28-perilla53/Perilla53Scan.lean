import Penstemon53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {f x lo top q : ℕ} {V : List ℕ} {test : ℕ → Bool}

/-- Check the supplied factors once per interval. No restriction on the
input list of outside children is needed in the eventual search equality. -/
def prlGuard (V : List ℕ) : Bool :=
  V.all fun q => Nat.blt 1 q && (q.blt 54 || q%3 == 1)

def prlGood (V : List ℕ) : Prop :=
  ∀ s ∈ V, 2 ≤ s ∧ (53 < s → s%3 = 1)

theorem prl_guard (checked : prlGuard V = true) : prlGood V := by
  unfold prlGuard at checked
  intro s m
  have hit := List.all_eq_true.mp checked s m
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq] at hit
  exact ⟨hit.1, by omega⟩

/-- Past 53 a sorted suffix preserves every residue modulo three. When
the current residue is wrong the entire original scan already succeeds. -/
theorem prl_suffix (sorted : (q::V).Pairwise (· ≤ ·)) (good : prlGood (q::V))
    (accept : ∀ y, y%3 ≠ 2 → test y = true)
    (room : top < x*2^(f+1)) (far : 53 < q) (bad : x%3 ≠ 2) :
    oxsScan (oxsGen test lo top f) x top (q::V) = true := by
  by_cases inside : x ≤ top
  · have suffix : ∀ s ∈ q::V, 2 ≤ s ∧ s%3 = 1 := by
      intro s m
      have lower : q ≤ s := (List.mem_cons.mp m).elim
        (fun e => e.ge) ((List.pairwise_cons.mp sorted).1 s)
      exact ⟨(good s m).1, (good s m).2 (far.trans_le lower)⟩
    have stable : ∀ y s : ℕ, y%3 ≠ 2 → s%3 = 1 → (y*s)%3 ≠ 2 := by
      intro y s miss one
      rw [Nat.mul_mod, one, mul_one, Nat.mod_mod]
      exact miss
    have clear := pwl_clear (lo := lo) (P := fun y => y%3 ≠ 2) (Q := fun s => s%3 = 1)
      accept stable suffix bad inside room
    rw [oxsGen, Bool.and_eq_true] at clear
    exact clear.2
  have over : top.blt (x*q) = true := by
    rw [Nat.blt_eq]
    exact (lt_of_not_ge inside).trans_le (Nat.le_mul_of_pos_right _ (by omega : 0 < q))
  rw [oxsScan, over, Bool.true_or]

/-- At the first factor above 53, either skip the suffix or hand it to
the original generator. No descendant of that suffix needs another cut. -/
def prlScan (base next : ℕ → List ℕ → Bool) (x top : ℕ) : List ℕ → Bool
  | [] => true
  | q::V =>
    if Nat.blt 53 q then x%3 != 2 || oxsScan base x top (q::V)
    else top.blt (x*q) || (next (x*q) (oxsRest q V) && prlScan base next x top V)

theorem prl_scan {next : ℕ → List ℕ → Bool}
    (sorted : V.Pairwise (· ≤ ·)) (good : prlGood V)
    (accept : ∀ y, y%3 ≠ 2 → test y = true) (room : top < x*2^(f+1))
    (step : ∀ (y : ℕ) (W : List ℕ), W.Pairwise (· ≤ ·) → prlGood W → top < y*2^f →
      next y W = oxsGen test lo top f y W) :
    prlScan (oxsGen test lo top f) next x top V = oxsScan (oxsGen test lo top f) x top V := by
  induction V with
  | nil => rfl
  | cons q V ih =>
    rw [prlScan]
    by_cases far : Nat.blt 53 q = true
    · rw [if_pos far]
      by_cases right : x%3 = 2
      · rw [right, bne_self_eq_false, Bool.false_or]
      have skip : (x%3 != 2) = true := bne_iff_ne.mpr right
      rw [skip, Bool.true_or]
      rw [Nat.blt_eq] at far
      exact (prl_suffix (lo := lo) sorted good accept room far right).symm
    have tail := (List.pairwise_cons.mp sorted).2
    have later : prlGood V := fun s m => good s (List.mem_cons_of_mem _ m)
    have rest : (oxsRest q V).Pairwise (· ≤ ·) ∧ prlGood (oxsRest q V) := by
      unfold oxsRest
      split
      · exact ⟨sorted,good⟩
      exact ⟨tail,later⟩
    have two := (good q (List.mem_cons_self ..)).1
    rw [if_neg far, oxsScan, step _ _ rest.1 rest.2 (pwl_fuel room two), ih tail later]

def prlGen (test : ℕ → Bool) (lo top : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | f+1, x, V => (Bool.not (lo.blt x) || test x) &&
      prlScan (oxsGen test lo top f) (prlGen test lo top f) x top V

theorem prl_gen (sorted : V.Pairwise (· ≤ ·)) (good : prlGood V)
    (accept : ∀ y, y%3 ≠ 2 → test y = true) (room : top < x*2^f) :
    prlGen test lo top f x V = oxsGen test lo top f x V := by
  induction f generalizing x V with
  | zero => rfl
  | succ f ih =>
    exact congrArg (fun v => (Bool.not (lo.blt x) || test x) && v)
      (prl_scan (lo := lo) (next := prlGen test lo top f) sorted good accept room
        (fun _ _ order ok bound => ih order ok bound))

#print axioms prl_guard
#print axioms prl_suffix
#print axioms prl_scan
#print axioms prl_gen

end FiveSeedForest
