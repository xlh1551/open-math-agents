import AspenArithmetic
import Mathlib.Algebra.BigOperators.Intervals

open Finset
open scoped BigOperators

namespace FiveSeedForest

theorem aspen_linear_sum (n a b : ℕ) :
    2 * (∑ i ∈ range (n + 1), (a * i + b) * (alderCatalan i * alderCatalan (n - i))) =
      (a * n + 2 * b) * alderCatalan (n + 1) := by
  let weight (i : ℕ) := (a * i + b) * (alderCatalan i * alderCatalan (n - i))
  have reflect : (∑ i ∈ range (n + 1), weight (n - i)) =
      ∑ i ∈ range (n + 1), weight i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect weight (n + 1)
  change 2 * (∑ i ∈ range (n + 1), weight i) = (a * n + 2 * b) * alderCatalan (n + 1)
  calc
    _ = (∑ i ∈ range (n + 1), weight i) + ∑ i ∈ range (n + 1), weight (n - i) := by
      rw [reflect, two_mul]
    _ = ∑ i ∈ range (n + 1), (weight i + weight (n - i)) := sum_add_distrib.symm
    _ = ∑ i ∈ range (n + 1), (a * n + 2 * b) * (alderCatalan i * alderCatalan (n - i)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have pair : i + (n - i) = n := by omega
      unfold weight
      rw [show n - (n - i) = i by omega]
      calc
        _ = (a * (i + (n - i)) + 2 * b) * (alderCatalan i * alderCatalan (n - i)) := by ring
        _ = _ := by rw [pair]
    _ = _ := by rw [← mul_sum, ← alder_recur]

theorem aspen_recurrence (j : ℕ) :
    (j + 2) * alderCatalan (j + 1) = (4 * j + 2) * alderCatalan j := by
  have cat_zero : alderCatalan 0 = 1 := by rw [alderCatalan]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [alder_recur 0]
      simp [cat_zero]
    | succ n =>
      have shift : (∑ i ∈ range (n + 1 + 1), (i + 1) *
          (alderCatalan i * alderCatalan (n + 1 - i))) =
          alderCatalan (n + 1) + ∑ i ∈ range (n + 1), (4 * i + 2) *
            (alderCatalan i * alderCatalan (n - i)) := by
        rw [sum_range_succ']
        simp only [zero_add, one_mul, cat_zero, Nat.sub_zero]
        rw [add_comm _ (alderCatalan (n + 1))]
        apply congrArg (alderCatalan (n + 1) + ·)
        apply sum_congr rfl
        intro i hi
        simpa only [mul_assoc, show n + 1 - (i + 1) = n - i by omega] using
          congrArg (fun x : ℕ => x * alderCatalan (n - i)) (ih i (mem_range.mp hi))
      calc
        _ = 2 * (∑ i ∈ range (n + 1 + 1), (i + 1) *
              (alderCatalan i * alderCatalan (n + 1 - i))) := by
          simpa only [one_mul, mul_one] using (aspen_linear_sum (n + 1) 1 1).symm
        _ = 2 * (alderCatalan (n + 1) + ∑ i ∈ range (n + 1), (4 * i + 2) *
              (alderCatalan i * alderCatalan (n - i))) := congrArg (fun x : ℕ => 2 * x) shift
        _ = _ := by
          rw [mul_add, aspen_linear_sum n 4 2]
          ring

#print axioms aspen_linear_sum
#print axioms aspen_recurrence

end FiveSeedForest
