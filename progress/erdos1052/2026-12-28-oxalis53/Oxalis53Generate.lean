import Oxalis53Scan

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {f x w lo top c i : ℕ} {V : List ℕ}

/-- The current partial product is x. A failure to supply enough
multiplication steps is always reported as an unfinished search. -/
def oxsGen (test : ℕ → Bool) (lo top : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | f+1, x, V => (Bool.not (lo.blt x) || test x) &&
      oxsScan (oxsGen test lo top f) x top V

theorem oxs_gen {test : ℕ → Bool}
    (sorted : V.Pairwise (· ≤ ·)) (cover : oxsCover w V)
    (wp : 0 < w) (fuel : w < 2^f) (low : lo < x*w) (high : x*w ≤ top)
    (ok : oxsGen test lo top f x V = true) : test (x*w) = true := by
  induction f generalizing x w V with
  | zero => rw [pow_zero] at fuel; omega
  | succ f ih =>
    rw [oxsGen, Bool.and_eq_true] at ok
    by_cases one : w = 1
    · rw [one, mul_one] at low ⊢
      have reach : lo.blt x = true := by rw [Nat.blt_eq]; exact low
      rw [reach, Bool.not_true, Bool.false_or] at ok
      exact ok.1
    obtain ⟨q,z,W,two,eq,order,sub,child⟩ := oxs_scan sorted cover wp one high ok.2
    have zp : 0 < z := Nat.pos_of_ne_zero fun zero => by rw [eq, zero, mul_zero] at wp; omega
    have small : z < 2^f := by
      rw [eq, pow_succ'] at fuel
      have le := Nat.mul_le_mul_right z two
      omega
    rw [eq, ←mul_assoc] at low high ⊢
    exact ih order sub zp small low high child

/-- A callback receives the exact dyadic exponent i and the whole
shift x. The odd part is generated using the sorted factor list V. -/
def oxsAll (test : ℕ → ℕ → Bool) (lo top c : ℕ) (V : List ℕ) : Bool :=
  (List.range c).all fun a =>
    let i := a+1
    top.blt (2^i) || oxsGen (test i) lo top (Nat.log2 top+1) (2^i) V

theorem oxs_all {test : ℕ → ℕ → Bool}
    (sorted : V.Pairwise (· ≤ ·)) (cover : oxsCover w V)
    (pos : 1 ≤ i) (budget : i ≤ c) (low : lo < 2^i*w) (high : 2^i*w ≤ top)
    (ok : oxsAll test lo top c V = true) : test i (2^i*w) = true := by
  have wp : 0 < w := Nat.pos_of_ne_zero fun zero => by rw [zero, mul_zero] at low; omega
  have within : 2^i ≤ top := (Nat.le_mul_of_pos_right _ wp).trans high
  have below : w ≤ top := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)).trans high
  have fuel : w < 2^(Nat.log2 top+1) := by
    have nz : top ≠ 0 := by omega
    apply below.trans_lt
    exact lt_of_not_ge fun le => (Nat.not_succ_le_self _) ((Nat.le_log2 nz).mpr le)
  have check := List.all_eq_true.mp ok (i-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel pos, ger_blt within, Bool.false_or] at check
  exact oxs_gen sorted cover wp fuel low high check

#print axioms oxs_gen
#print axioms oxs_all

end FiveSeedForest
