import Passiflora53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {f x lo top q : ℕ} {V : List ℕ} {test : ℕ → Bool}

theorem pwl_fuel (room : top < x*2^(f+1)) (two : 2 ≤ q) :
    top < x*q*2^f := by
  rw [pow_succ', ←mul_assoc] at room
  exact room.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left x two))

/-- When the test succeeds on every element of a multiplicatively
stable class, every generated extension succeeds. The strict fuel
bound is essential because zero fuel itself reports failure. -/
theorem pwl_clear {P Q : ℕ → Prop}
    (accept : ∀ y, P y → test y = true)
    (stable : ∀ y s, P y → Q s → P (y*s))
    (good : ∀ s ∈ V, 2 ≤ s ∧ Q s) (start : P x)
    (inside : x ≤ top) (room : top < x*2^f) :
    oxsGen test lo top f x V = true := by
  induction f generalizing x V with
  | zero =>
    rw [pow_zero, mul_one] at room
    exact (room.not_ge inside).elim
  | succ f ih =>
    rw [oxsGen, accept x start, Bool.or_true, Bool.true_and]
    induction V with
    | nil => rfl
    | cons q V rest =>
      obtain ⟨two, allowed⟩ := good q (List.mem_cons_self ..)
      have later : ∀ s ∈ V, 2 ≤ s ∧ Q s := fun s m => good s (List.mem_cons_of_mem _ m)
      rw [oxsScan]
      by_cases small : x*q ≤ top
      · have kept : ∀ s ∈ oxsRest q V, 2 ≤ s ∧ Q s := by
          unfold oxsRest
          split
          · exact good
          exact later
        rw [ger_blt small, Bool.false_or, Bool.and_eq_true]
        exact ⟨ih kept (stable x q start allowed) small (pwl_fuel room two), rest later⟩
      have over : top.blt (x*q) = true := by rw [Nat.blt_eq]; exact lt_of_not_ge small
      rw [over, Bool.true_or]

theorem pwl_oversize {next : ℕ → List ℕ → Bool}
    (over : top < x*q) (later : ∀ s ∈ V, q ≤ s) :
    oxsScan next x top V = true := by
  cases V with
  | nil => rfl
  | cons s V =>
    have big := over.trans_le (Nat.mul_le_mul_left x (later s (List.mem_cons_self ..)))
    have cmp : top.blt (x*s) = true := by rw [Nat.blt_eq]; exact big
    rw [oxsScan, cmp, Bool.true_or]

/-- Only the first factor is deleted. All branches using it have an
automatically successful callback, even below the lower endpoint. -/
theorem pwl_first (two : 2 ≤ q) (later : ∀ s ∈ V, q ≤ s)
    (accept : ∀ y, q ∣ y → test y = true) (room : top < x*2^f) :
    oxsGen test lo top f x (q::V) = oxsGen test lo top f x V := by
  cases f with
  | zero => rfl
  | succ f =>
    rw [oxsGen, oxsGen, oxsScan]
    by_cases small : x*q ≤ top
    · have good : ∀ s ∈ oxsRest q V, 2 ≤ s ∧ True := by
        intro s sm
        refine ⟨two.trans ?_, trivial⟩
        unfold oxsRest at sm
        split at sm
        · exact (List.mem_cons.mp sm).elim (fun eq => eq.ge) (later s)
        exact later s sm
      have yes := pwl_clear (lo := lo) (Q := fun _ => True) (P := fun y => q ∣ y) accept
        (fun y s hit _ => dvd_mul_of_dvd_left hit s) good (dvd_mul_left q x)
        small (pwl_fuel room two)
      rw [ger_blt small, Bool.false_or, yes, Bool.true_and]
    have over := lt_of_not_ge small
    have cmp : top.blt (x*q) = true := by rw [Nat.blt_eq]; exact over
    rw [cmp, Bool.true_or, pwl_oversize over later]

#print axioms pwl_fuel
#print axioms pwl_clear
#print axioms pwl_oversize
#print axioms pwl_first

end FiveSeedForest
