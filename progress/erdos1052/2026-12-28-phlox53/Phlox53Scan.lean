import Phlox53Power

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {f x lo top q : ℕ} {V : List ℕ} {test : ℕ → Bool}

/-- The current and all later factors can be used only as the
last factor. In particular no new list of factors is built. -/
def phxLine (test : ℕ → Bool) (lo top x : ℕ) : List ℕ → Bool
  | [] => true
  | q::V => top.blt (x*q) ||
      ((Bool.not (lo.blt (x*q)) || test (x*q)) && phxLine test lo top x V)

theorem phx_line (sorted : V.Pairwise (· ≤ ·)) (good : prlGood V)
    (room : top < x*2^(f+1)) (last : ∀ q ∈ V, top < x*q*q) :
    phxLine test lo top x V = oxsScan (oxsGen test lo top f) x top V := by
  induction V with
  | nil => rfl
  | cons q V ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have later : prlGood V := fun s m => good s (List.mem_cons_of_mem _ m)
    rw [phxLine, oxsScan, ih tail later (fun s m => last s (List.mem_cons_of_mem _ m))]
    by_cases fit : x*q ≤ top
    · have two := (good q (List.mem_cons_self ..)).1
      have fuel := pwl_fuel room two
      have rest : ∀ s ∈ oxsRest q V, q ≤ s := by
        unfold oxsRest
        split
        · intro s m
          exact (List.mem_cons.mp m).elim (fun e => e.ge) (head s)
        exact head
      cases f with
      | zero =>
        rw [pow_zero, mul_one] at fuel
        exact (fuel.not_ge fit).elim
      | succ f =>
        rw [oxsGen, pwl_oversize (last q (List.mem_cons_self ..)) rest, Bool.and_true]
    have over : top.blt (x*q) = true := Nat.blt_eq.mpr (lt_of_not_ge fit)
    rw [over, Bool.true_or, Bool.true_or]

/-- Use the residue test above 53 and a flat scan as soon as even
two copies of the smallest remaining factor would exceed the cap. -/
def phxScan (test : ℕ → Bool) (next : ℕ → List ℕ → Bool) (lo top x : ℕ) :
    List ℕ → Bool
  | [] => true
  | q::V =>
    if Nat.blt 53 q && x%3 != 2 then true
    else if top.blt (x*q) then true
    else if top.blt (x*q*q) then phxLine test lo top x (q::V)
    else next (x*q) (oxsRest q V) && phxScan test next lo top x V

theorem phx_scan {next : ℕ → List ℕ → Bool}
    (sorted : V.Pairwise (· ≤ ·)) (good : prlGood V)
    (accept : ∀ y, y%3 ≠ 2 → test y = true) (room : top < x*2^(f+1))
    (step : ∀ (y : ℕ) (W : List ℕ), W.Pairwise (· ≤ ·) → prlGood W → top < y*2^f →
      next y W = oxsGen test lo top f y W) :
    phxScan test next lo top x V = oxsScan (oxsGen test lo top f) x top V := by
  induction V with
  | nil => rfl
  | cons q V ih =>
    rw [phxScan]
    split
    · rename_i skip
      rw [Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at skip
      exact (prl_suffix (lo := lo) sorted good accept room skip.1 skip.2).symm
    split
    · rename_i over
      rw [oxsScan, over, Bool.true_or]
    rename_i fit
    split
    · rename_i last
      rw [Nat.blt_eq] at last
      apply phx_line sorted good room
      intro s m
      have le : q ≤ s := (List.mem_cons.mp m).elim
        (fun e => e.ge) ((List.pairwise_cons.mp sorted).1 s)
      exact last.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left x le) le)
    have tail := (List.pairwise_cons.mp sorted).2
    have later : prlGood V := fun s m => good s (List.mem_cons_of_mem _ m)
    have rest : (oxsRest q V).Pairwise (· ≤ ·) ∧ prlGood (oxsRest q V) := by
      unfold oxsRest
      split
      · exact ⟨sorted,good⟩
      exact ⟨tail,later⟩
    have two := (good q (List.mem_cons_self ..)).1
    have inside : x*q ≤ top := le_of_not_gt (fun lt => fit (Nat.blt_eq.mpr lt))
    rw [oxsScan, ger_blt inside, Bool.false_or, step _ _ rest.1 rest.2 (pwl_fuel room two),
      ih tail later]

def phxGen (test : ℕ → Bool) (lo top : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | f+1, x, V => (Bool.not (lo.blt x) || test x) &&
      phxScan test (phxGen test lo top f) lo top x V

theorem phx_gen (sorted : V.Pairwise (· ≤ ·)) (good : prlGood V)
    (accept : ∀ y, y%3 ≠ 2 → test y = true) (room : top < x*2^f) :
    phxGen test lo top f x V = oxsGen test lo top f x V := by
  induction f generalizing x V with
  | zero => rfl
  | succ f ih =>
    exact congrArg (fun v => (Bool.not (lo.blt x) || test x) && v)
      (phx_scan (lo := lo) (next := phxGen test lo top f) sorted good accept room
        (fun _ _ order ok bound => ih order ok bound))

#print axioms phx_line
#print axioms phx_scan
#print axioms phx_gen

end FiveSeedForest
